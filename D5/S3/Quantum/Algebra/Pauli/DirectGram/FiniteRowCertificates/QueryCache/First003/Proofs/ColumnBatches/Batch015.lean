/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch015.coefficient_0214_2230
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0214_2230 :
    rowColumnCheck integerGrams directData pair0214 2230 = true := by
  apply row_decoded_column integerGrams directData pair0214 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2230
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0214 pair2230
      3 19 57 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0214.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0214 pair2230
        214 2230 2 1 3 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 64 19
        144 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 57 19
        146 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 64 3
        146 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 57 3
        144 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1337 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0214_2276 :
    rowColumnCheck integerGrams directData pair0214 2276 = true := by
  apply row_decoded_column integerGrams directData pair0214 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0214 pair2276
      3 19 65 66 0
      0 0 0 0
      pair_query0214.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0214 pair2276
        214 2276 2 1 3 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 66 19
        178 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 65 19
        176 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 66 3
        176 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 65 3
        178 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0215_0215 :
    rowColumnCheck integerGrams directData pair0215 215 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0215
    215 pair_query0215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0215
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0215
      3 20 3 20 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0215.permutations pair_query0215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0215
        215 215 134 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0215
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 20 20
        0 0 3 20 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 3 20
        134 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0221 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 20 3
        134 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1343 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 3 3
        0 0 20 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1360 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1343 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0215_0277 :
    rowColumnCheck integerGrams directData pair0215 277 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0277
    277 pair_query0277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0277
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0277
      3 20 4 19 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0215.permutations pair_query0277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0277
        215 277 134 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0277
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 19 20
        132 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 4 20
        2 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 19 3
        2 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 4 3
        132 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0215_0338 :
    rowColumnCheck integerGrams directData pair0215 338 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0338
    338 pair_query0338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0338
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0338
      3 20 5 18 0
      0 0 0 0
      pair_query0215.permutations pair_query0338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0338
        215 338 134 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0338
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 18 20
        140 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 5 20
        10 2 9 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 18 3
        10 2 11 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 5 3
        140 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0215_0398 :
    rowColumnCheck integerGrams directData pair0215 398 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0398
    398 pair_query0398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0398
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0398
      3 20 6 17 0
      0 0 0 0
      pair_query0215.permutations pair_query0398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0398
        215 398 134 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0398
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 17 20
        12 2 9 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 6 20
        138 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 17 3
        138 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1346 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 6 3
        12 2 11 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1357 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0215_0457 :
    rowColumnCheck integerGrams directData pair0215 457 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0457
    457 pair_query0457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0457
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0457
      3 20 7 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0215.permutations pair_query0457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0457
        215 457 134 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0457
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 16 20
        4 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 7 20
        130 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 16 3
        130 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1347 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 7 3
        4 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1356 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0215_0693 :
    rowColumnCheck integerGrams directData pair0215 693 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0693
    693 pair_query0693.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0693
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0693
      3 20 11 22 0
      0 0 0 0
      pair_query0215.permutations pair_query0693.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0693
        215 693 134 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0693
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 22 20
        68 1 3 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 11 20
        194 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 22 3
        194 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1351 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 11 3
        68 1 24 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0215_0906 :
    rowColumnCheck integerGrams directData pair0215 906 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair0906
    906 pair_query0906.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0906
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair0906
      3 20 15 21 0
      0 0 0 0
      pair_query0215.permutations pair_query0906.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair0906
        215 906 134 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0906
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 21 20
        64 1 3 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 15 20
        198 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 21 3
        198 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 15 3
        64 1 34 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0215_1425 :
    rowColumnCheck integerGrams directData pair0215 1425 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair1425
    1425 pair_query1425.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair1425
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair1425
      3 20 26 34 0
      0 0 0 0
      pair_query0215.permutations pair_query1425.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair1425
        215 1425 134 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query1425
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 34 20
        34 1 3 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 26 20
        164 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 34 3
        164 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1366 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 26 3
        34 1 24 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0215_1464 :
    rowColumnCheck integerGrams directData pair0215 1464 = true := by
  apply row_decoded_column integerGrams directData pair0215 pair1464
    1464 pair_query1464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair1464
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0215 pair1464
      3 20 27 33 0
      0 0 0 0
      pair_query0215.permutations pair_query1464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0215 pair1464
        215 1464 134 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0215 pair_query1464
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 27 33 20
        166 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0228 ordered_query2231
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 27 20
        32 1 3 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 33 3
        32 1 34 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 33 27 3
        166 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1373 ordered_query1812
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0216_0216 :
    rowColumnCheck integerGrams directData pair0216 216 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0216
    216 pair_query0216.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0216
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0216
      3 21 3 21 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0216.permutations pair_query0216.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0216
        216 216 198 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0216
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 21 21
        0 0 3 21 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 3 21
        198 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 21 3
        198 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 3 3
        0 0 21 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1410 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0216_0463 :
    rowColumnCheck integerGrams directData pair0216 463 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0463
    463 pair_query0463.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0463
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0463
      3 21 7 22 0
      0 0 0 0
      pair_query0216.permutations pair_query0463.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0463
        216 463 198 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0463
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 22 21
        4 1 3 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 7 21
        194 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 22 3
        194 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 7 3
        4 1 24 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0216_0519 :
    rowColumnCheck integerGrams directData pair0216 519 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0519
    519 pair_query0519.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0519
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0519
      3 21 8 19 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0216.permutations pair_query0519.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0519
        216 519 198 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0519
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 19 21
        196 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 8 21
        2 1 3 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 19 3
        2 1 15 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 8 3
        196 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0216_0576 :
    rowColumnCheck integerGrams directData pair0216 576 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0576
    576 pair_query0576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0576
      3 21 9 18 0
      0 0 0 0
      pair_query0216.permutations pair_query0576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0576
        216 576 198 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0576
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 18 21
        204 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 9 21
        10 2 9 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 18 3
        10 2 12 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 9 3
        204 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0216_0632 :
    rowColumnCheck integerGrams directData pair0216 632 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0632
    632 pair_query0632.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0632
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0632
      3 21 10 17 0
      0 0 0 0
      pair_query0216.permutations pair_query0632.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0632
        216 632 198 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0632
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 17 21
        76 2 9 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 10 21
        138 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 17 3
        138 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 10 3
        76 2 11 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0216_0687 :
    rowColumnCheck integerGrams directData pair0216 687 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0687
    687 pair_query0687.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0687
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0687
      3 21 11 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0216.permutations pair_query0687.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0687
        216 687 198 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0687
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 16 21
        68 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 11 21
        130 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 16 3
        130 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 11 3
        68 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0216_0905 :
    rowColumnCheck integerGrams directData pair0216 905 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair0905
    905 pair_query0905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0905
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair0905
      3 21 15 20 0
      0 0 0 0
      pair_query0216.permutations pair_query0905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair0905
        216 905 198 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0905
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 20 21
        64 1 3 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 15 21
        134 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0221 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 20 3
        134 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 15 3
        64 1 24 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0216_1426 :
    rowColumnCheck integerGrams directData pair0216 1426 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair1426
    1426 pair_query1426.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair1426
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair1426
      3 21 26 35 0
      0 0 0 0
      pair_query0216.permutations pair_query1426.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair1426
        216 1426 198 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query1426
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 35 21
        34 1 3 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 26 21
        228 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 35 3
        228 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 26 3
        34 1 25 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1013 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0216_1503 :
    rowColumnCheck integerGrams directData pair0216 1503 = true := by
  apply row_decoded_column integerGrams directData pair0216 pair1503
    1503 pair_query1503.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair1503
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0216 pair1503
      3 21 28 33 0
      0 0 0 0
      pair_query0216.permutations pair_query1503.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0216 pair1503
        216 1503 198 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0216 pair_query1503
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 33 21
        230 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0229 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 28 21
        32 1 3 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 33 3
        32 1 35 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 28 3
        230 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
