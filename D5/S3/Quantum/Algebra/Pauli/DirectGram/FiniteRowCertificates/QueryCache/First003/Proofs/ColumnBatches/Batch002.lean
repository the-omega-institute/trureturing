/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch002.coefficient_0198_2275
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0198_2275 :
    rowColumnCheck integerGrams directData pair0198 2275 = true := by
  apply row_decoded_column integerGrams directData pair0198 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0198 pair2275
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0198 pair2275
      3 3 65 65 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0198.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0198 pair2275
        198 2275 0 0 3 65 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0198 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 65 3
        178 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0266 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0198_2277 :
    rowColumnCheck integerGrams directData pair0198 2277 = true := by
  apply row_decoded_column integerGrams directData pair0198 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0198 pair2277
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0198 pair2277
      3 3 66 66 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0198.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0198 pair2277
        198 2277 0 0 3 66 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0198 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 66 3
        176 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0267 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0199_0007 :
    rowColumnCheck integerGrams directData pair0199 7 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0007
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0007
      3 4 0 7 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0199.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0007
        199 7 132 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 7 4
        128 1 10 11 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 0 4
        4 1 3 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 7 3
        4 1 10 13 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 0 3
        128 1 1 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0275 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0040 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0199_0072 :
    rowColumnCheck integerGrams directData pair0199 72 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0072
      3 4 1 6 0
      0 0 0 0
      pair_query0199.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0072
        199 72 132 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 6 4
        136 1 30 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 1 4
        12 2 9 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 6 3
        12 2 10 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 1 3
        136 1 1 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0060 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0199_0136 :
    rowColumnCheck integerGrams directData pair0199 136 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0136
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0136
      3 4 2 5 0
      0 0 0 0
      pair_query0199.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0136
        199 136 132 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 5 4
        8 1 30 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 2 4
        140 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 5 3
        140 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 2 3
        8 1 1 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0060 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0199_0199 :
    rowColumnCheck integerGrams directData pair0199 199 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0199
    199 pair_query0199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0199
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0199
      3 4 3 4 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0199.permutations pair_query0199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0199
        199 199 132 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0199
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 4 4
        0 0 3 4 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0204 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 3 4
        132 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 4 3
        132 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 3 3
        0 0 4 3 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0271 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0199_0515 :
    rowColumnCheck integerGrams directData pair0199 515 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0515
    515 pair_query0515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0515
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0515
      3 4 8 15 0
      0 0 0 0
      pair_query0199.permutations pair_query0515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0515
        199 515 132 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0515
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 15 4
        196 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 8 4
        64 1 3 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 15 3
        64 1 30 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 8 3
        196 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0199_0572 :
    rowColumnCheck integerGrams directData pair0199 572 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0572
    572 pair_query0572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0572
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0572
      3 4 9 14 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0199.permutations pair_query0572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0572
        199 572 132 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0572
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 14 4
        204 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0210 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 9 4
        72 2 9 21 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0215 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 14 3
        72 2 24 18 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0277 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 9 3
        204 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0282 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0199_0628 :
    rowColumnCheck integerGrams directData pair0199 628 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0628
    628 pair_query0628.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0628
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0628
      3 4 10 13 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0199.permutations pair_query0628.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0628
        199 628 132 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0628
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 13 4
        76 2 9 25 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 10 4
        200 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 13 3
        200 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 10 3
        76 2 20 18 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0199_0683 :
    rowColumnCheck integerGrams directData pair0199 683 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair0683
    683 pair_query0683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair0683
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair0683
      3 4 11 12 0
      0 0 0 0
      pair_query0199.permutations pair_query0683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair0683
        199 683 132 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query0683
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 12 4
        68 1 3 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 11 4
        192 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 12 3
        192 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 11 3
        68 1 20 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0813 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0199_1103 :
    rowColumnCheck integerGrams directData pair0199 1103 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair1103
    1103 pair_query1103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair1103
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair1103
      3 4 19 20 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0199.permutations pair_query1103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair1103
        199 1103 132 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query1103
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 20 4
        2 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 19 4
        134 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0221 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 20 3
        134 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 19 3
        2 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0199_1418 :
    rowColumnCheck integerGrams directData pair0199 1418 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair1418
    1418 pair_query1418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair1418
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair1418
      3 4 26 27 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0199.permutations pair_query1418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair1418
        199 1418 132 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query1418
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 27 4
        34 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 27 26 4
        166 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0228 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 27 3
        166 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1812
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 26 3
        34 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0199_1684 :
    rowColumnCheck integerGrams directData pair0199 1684 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair1684
    1684 pair_query1684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair1684
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair1684
      3 4 33 34 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0199.permutations pair_query1684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair1684
        199 1684 132 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query1684
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 34 4
        32 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 33 4
        164 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0235 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 34 3
        164 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0301 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 33 3
        32 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0199_1901 :
    rowColumnCheck integerGrams directData pair0199 1901 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair1901
    1901 pair_query1901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair1901
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair1901
      3 4 40 41 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0199.permutations pair_query1901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair1901
        199 1901 132 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query1901
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 41 4
        1 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 40 4
        133 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0242 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 41 3
        133 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0308 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 40 3
        1 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0199_2126 :
    rowColumnCheck integerGrams directData pair0199 2126 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair2126
    2126 pair_query2126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair2126
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair2126
      3 4 50 51 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0199.permutations pair_query2126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair2126
        199 2126 132 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query2126
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 51 4
        17 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 50 4
        149 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0252 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 51 3
        149 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0318 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 50 3
        17 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0199_2251 :
    rowColumnCheck integerGrams directData pair0199 2251 = true := by
  apply row_decoded_column integerGrams directData pair0199 pair2251
    2251 pair_query2251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0199 pair2251
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0199 pair2251
      3 4 60 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0199.permutations pair_query2251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0199 pair2251
        199 2251 132 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0199 pair_query2251
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 61 4
        16 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 60 4
        148 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0262 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 61 3
        148 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0328 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 60 3
        16 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0200_0006 :
    rowColumnCheck integerGrams directData pair0200 6 = true := by
  apply row_decoded_column integerGrams directData pair0200 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair0006
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0200 pair0006
      3 5 0 6 0
      0 0 0 0
      pair_query0200.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0200 pair0006
        200 6 140 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0200 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 6 5
        128 1 10 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 0 5
        12 2 9 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 6 3
        12 2 17 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 0 3
        128 1 31 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0200_0073 :
    rowColumnCheck integerGrams directData pair0200 73 = true := by
  apply row_decoded_column integerGrams directData pair0200 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair0073
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0200 pair0073
      3 5 1 7 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0200.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0200 pair0073
        200 73 140 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0200 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 7 5
        136 1 30 31 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 1 5
        4 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 7 3
        4 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 1 3
        136 1 21 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0860 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0200_0135 :
    rowColumnCheck integerGrams directData pair0200 135 = true := by
  apply row_decoded_column integerGrams directData pair0200 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair0135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0200 pair0135
      3 5 2 4 0
      0 0 0 0
      pair_query0200.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0200 pair0135
        200 135 140 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0200 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 4 5
        8 1 30 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 2 5
        132 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 4 3
        132 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 2 3
        8 1 11 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0460 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0200_0200 :
    rowColumnCheck integerGrams directData pair0200 200 = true := by
  apply row_decoded_column integerGrams directData pair0200 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0200 pair0200
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0200 pair0200
      3 5 3 5 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0200.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0200 pair0200
        200 200 140 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0200 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 5 5
        0 0 3 5 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 3 5
        140 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 5 3
        140 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 3 3
        0 0 5 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0338 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
