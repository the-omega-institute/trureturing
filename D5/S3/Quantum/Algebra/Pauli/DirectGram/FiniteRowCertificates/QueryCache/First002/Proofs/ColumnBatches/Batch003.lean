/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch003.coefficient_0134_2224
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0134_2224 :
    rowColumnCheck integerGrams directData pair0134 2224 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair2224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair2224
      2 3 57 58 0
      0 0 0 0
      pair_query0134.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair2224
        134 2224 8 1 10 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 58 3
        152 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 57 3
        144 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 58 2
        144 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 57 2
        152 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_2243 :
    rowColumnCheck integerGrams directData pair0134 2243 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair2243
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair2243
      2 3 59 60 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair2243
        134 2243 8 1 10 19 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 60 3
        16 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0193 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 59 3
        24 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0194 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 60 2
        24 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0260 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 59 2
        16 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0261 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0135_0006 :
    rowColumnCheck integerGrams directData pair0135 6 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0006
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0006
      2 4 0 6 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0135.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0006
        135 6 140 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 6 4
        136 1 10 11 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 0 4
        4 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0140 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 6 2
        4 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 0 2
        136 1 1 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0274 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0040 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0135_0073 :
    rowColumnCheck integerGrams directData pair0135 73 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0073
      2 4 1 7 0
      0 0 0 0
      pair_query0135.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0073
        135 73 140 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 7 4
        128 1 20 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0811 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 1 4
        12 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 7 2
        12 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 1 2
        128 1 1 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0070 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0135_0135 :
    rowColumnCheck integerGrams directData pair0135 135 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0135
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0135
      2 4 2 4 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0135.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0135
        135 135 140 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 4 4
        0 0 2 4 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 2 4
        140 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 4 2
        140 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 2 2
        0 0 4 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0270 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0135_0200 :
    rowColumnCheck integerGrams directData pair0135 200 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0200
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0200
      2 4 3 5 0
      0 0 0 0
      pair_query0135.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0200
        135 200 140 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 5 4
        8 1 20 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0811 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 3 4
        132 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 5 2
        132 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 3 2
        8 1 1 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0070 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0135_0514 :
    rowColumnCheck integerGrams directData pair0135 514 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0514
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0514
      2 4 8 14 0
      0 0 0 0
      pair_query0135.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0514
        135 514 140 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 14 4
        204 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 8 4
        64 1 2 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 14 2
        64 1 30 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 8 2
        204 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0135_0573 :
    rowColumnCheck integerGrams directData pair0135 573 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0573
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0573
      2 4 9 15 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0135.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0573
        135 573 140 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 15 4
        196 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 9 4
        72 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 15 2
        72 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 9 2
        196 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0135_0627 :
    rowColumnCheck integerGrams directData pair0135 627 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0627
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0627
      2 4 10 12 0
      0 0 0 0
      pair_query0135.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0627
        135 627 140 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 12 4
        68 1 2 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 10 4
        200 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 12 2
        200 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 10 2
        68 1 20 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0135_0684 :
    rowColumnCheck integerGrams directData pair0135 684 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0684
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair0684
      2 4 11 13 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0135.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair0684
        135 684 140 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 13 4
        76 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0145 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 11 4
        192 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0147 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 13 2
        192 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0279 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 11 2
        76 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0281 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0135_1055 :
    rowColumnCheck integerGrams directData pair0135 1055 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1055
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair1055
      2 4 18 20 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0135.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair1055
        135 1055 140 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 20 4
        2 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 18 4
        142 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0154 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 20 2
        142 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0286 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 18 2
        2 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0135_1377 :
    rowColumnCheck integerGrams directData pair0135 1377 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1377
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair1377
      2 4 25 27 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0135.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair1377
        135 1377 140 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 27 4
        34 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 25 4
        174 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0161 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 27 2
        174 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0293 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 25 2
        34 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0135_1650 :
    rowColumnCheck integerGrams directData pair0135 1650 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1650
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair1650
      2 4 32 34 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0135.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair1650
        135 1650 140 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 34 4
        32 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 32 4
        172 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0168 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 34 2
        172 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0300 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 32 2
        32 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0135_1874 :
    rowColumnCheck integerGrams directData pair0135 1874 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1874
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair1874
      2 4 39 41 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0135.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair1874
        135 1874 140 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 41 4
        1 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 39 4
        141 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0175 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 41 2
        141 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0307 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 39 2
        1 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0135_2109 :
    rowColumnCheck integerGrams directData pair0135 2109 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair2109
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair2109
      2 4 49 51 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0135.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair2109
        135 2109 140 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 51 4
        17 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 49 4
        157 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0185 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 51 2
        157 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0317 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 49 2
        17 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0135_2244 :
    rowColumnCheck integerGrams directData pair0135 2244 = true := by
  apply row_decoded_column integerGrams directData pair0135 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair2244
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0135 pair2244
      2 4 59 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0135.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0135 pair2244
        135 2244 140 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0135 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 61 4
        16 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 59 4
        156 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0195 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 61 2
        156 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0327 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 59 2
        16 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0136_0007 :
    rowColumnCheck integerGrams directData pair0136 7 = true := by
  apply row_decoded_column integerGrams directData pair0136 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0136 pair0007
      2 5 0 7 0
      0 0 0 0
      pair_query0136.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0136 pair0007
        136 7 132 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 7 5
        136 1 10 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 0 5
        12 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 7 2
        12 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 0 2
        136 1 21 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0136_0072 :
    rowColumnCheck integerGrams directData pair0136 72 = true := by
  apply row_decoded_column integerGrams directData pair0136 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0072
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0136 pair0072
      2 5 1 6 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0136.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0136 pair0072
        136 72 132 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 6 5
        128 1 20 21 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 1 5
        4 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 6 2
        4 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 1 2
        128 1 31 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0136_0136 :
    rowColumnCheck integerGrams directData pair0136 136 = true := by
  apply row_decoded_column integerGrams directData pair0136 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0136
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0136 pair0136
      2 5 2 5 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0136.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0136 pair0136
        136 136 132 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 5 5
        0 0 2 5 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 2 5
        132 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 5 2
        132 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 2 2
        0 0 5 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0337 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
