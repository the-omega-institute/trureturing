/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch003.coefficient_1054_2108
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1054_2108 :
    rowColumnCheck integerGrams directData pair1054 2108 = true := by
  apply row_decoded_column integerGrams directData pair1054 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1054 pair2108
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1054 pair2108
      18 19 49 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1054.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1054 pair2108
        1054 2108 8 1 14 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1054 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 49 50 19
        19 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1255 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 50 49 19
        27 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1256 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 50 18
        27 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1322 ordered_query3368
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 49 18
        19 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3301
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1054_2224 :
    rowColumnCheck integerGrams directData pair1054 2224 = true := by
  apply row_decoded_column integerGrams directData pair1054 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1054 pair2224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1054 pair2224
      18 19 57 58 0
      0 0 0 0
      pair_query1054.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1054 pair2224
        1054 2224 8 1 14 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1054 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 57 58 19
        154 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1263 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 58 57 19
        146 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1264 ordered_query3838
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 57 58 18
        146 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1330 ordered_query3904
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 57 18
        154 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1331 ordered_query3837
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1054_2243 :
    rowColumnCheck integerGrams directData pair1054 2243 = true := by
  apply row_decoded_column integerGrams directData pair1054 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1054 pair2243
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1054 pair2243
      18 19 59 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1054.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1054 pair2243
        1054 2243 8 1 14 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1054 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 59 60 19
        18 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1265 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 60 59 19
        26 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1266 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 60 18
        26 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1332 ordered_query4038
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 59 18
        18 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1333 ordered_query3971
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1055_0006 :
    rowColumnCheck integerGrams directData pair1055 6 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0006
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0006
      18 20 0 6 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1055.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0006
        1055 6 140 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 6 20
        138 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1206 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 0 20
        6 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1212 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 6 18
        6 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 0 18
        138 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1055_0073 :
    rowColumnCheck integerGrams directData pair1055 73 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0073
      18 20 1 7 0
      0 0 0 0
      pair_query1055.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0073
        1055 73 140 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 7 20
        130 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 7 1 20
        14 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1213 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 7 18
        14 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1341 ordered_query0487
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 1 18
        130 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1347 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1055_0135 :
    rowColumnCheck integerGrams directData pair1055 135 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0135
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0135
      18 20 2 4 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1055.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0135
        1055 135 140 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 4 20
        2 1 12 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1208 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 4 2 20
        142 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1210 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 4 18
        142 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1342 ordered_query0286
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 2 18
        2 1 14 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0562 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1055_0200 :
    rowColumnCheck integerGrams directData pair1055 200 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0200
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0200
      18 20 3 5 0
      0 0 0 0
      pair_query1055.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0200
        1055 200 140 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 5 20
        10 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 3 20
        134 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1211 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 5 18
        134 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1343 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 3 18
        10 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1055_0514 :
    rowColumnCheck integerGrams directData pair1055 514 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0514
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0514
      18 20 8 14 0
      0 0 0 0
      pair_query1055.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0514
        1055 514 140 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 14 20
        206 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1214 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 14 8 20
        66 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1220 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 14 18
        66 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query0956
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 8 18
        206 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1354 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1055_0573 :
    rowColumnCheck integerGrams directData pair1055 573 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0573
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0573
      18 20 9 15 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1055.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0573
        1055 573 140 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 15 20
        198 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1215 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 15 9 20
        74 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1221 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 15 18
        74 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1349 ordered_query1023
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 9 18
        198 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1055_0627 :
    rowColumnCheck integerGrams directData pair1055 627 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0627
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0627
      18 20 10 12 0
      0 0 0 0
      pair_query1055.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0627
        1055 627 140 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 12 20
        70 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1216 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 12 10 20
        202 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1218 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 12 18
        202 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1350 ordered_query0822
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 10 18
        70 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1055_0684 :
    rowColumnCheck integerGrams directData pair1055 684 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair0684
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair0684
      18 20 11 13 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1055.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair0684
        1055 684 140 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 13 20
        78 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1217 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 13 11 20
        194 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1219 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 13 18
        194 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1351 ordered_query0889
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 11 18
        78 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1353 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1055_1055 :
    rowColumnCheck integerGrams directData pair1055 1055 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair1055
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair1055
      18 20 18 20 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1055.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair1055
        1055 1055 140 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 20 20
        0 0 18 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 18 20
        140 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 20 18
        140 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 18 18
        0 0 20 18 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1358 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1055_1377 :
    rowColumnCheck integerGrams directData pair1055 1377 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair1377
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair1377
      18 20 25 27 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1055.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair1377
        1055 1377 140 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 27 20
        32 1 32 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1231 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 27 25 20
        172 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1233 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 27 18
        172 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1365 ordered_query1827
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 25 18
        32 1 34 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1382 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1055_1650 :
    rowColumnCheck integerGrams directData pair1055 1650 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair1650
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair1650
      18 20 32 34 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1055.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair1650
        1055 1650 140 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 34 20
        34 1 22 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1238 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 34 32 20
        174 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1240 ordered_query2164
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 32 34 18
        174 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1372 ordered_query2296
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 32 18
        34 1 24 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1055_1874 :
    rowColumnCheck integerGrams directData pair1055 1874 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair1874
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair1874
      18 20 39 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1055.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair1874
        1055 1874 140 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 41 20
        3 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1245 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 41 39 20
        143 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1247 ordered_query2633
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 39 41 18
        143 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1379 ordered_query2765
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 39 18
        3 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1381 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1055_2109 :
    rowColumnCheck integerGrams directData pair1055 2109 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair2109
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair2109
      18 20 49 51 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1055.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair2109
        1055 2109 140 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 49 51 20
        19 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1255 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 51 49 20
        159 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1257 ordered_query3303
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 49 51 18
        159 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1389 ordered_query3435
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 49 18
        19 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3301
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1055_2244 :
    rowColumnCheck integerGrams directData pair1055 2244 = true := by
  apply row_decoded_column integerGrams directData pair1055 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1055 pair2244
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1055 pair2244
      18 20 59 61 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1055.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1055 pair2244
        1055 2244 140 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1055 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 59 61 20
        18 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1265 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 61 59 20
        158 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1267 ordered_query3973
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 59 61 18
        158 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1399 ordered_query4105
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 59 18
        18 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3971
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1056_0010 :
    rowColumnCheck integerGrams directData pair1056 10 = true := by
  apply row_decoded_column integerGrams directData pair1056 pair0010
    10 pair_query0010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1056 pair0010
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1056 pair0010
      18 21 0 10 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1056.permutations pair_query0010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1056 pair0010
        1056 10 204 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1056 pair_query0010
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 10 21
        138 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1206 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 0 21
        70 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1216 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 10 18
        70 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 0 18
        138 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1056_0077 :
    rowColumnCheck integerGrams directData pair1056 77 = true := by
  apply row_decoded_column integerGrams directData pair1056 pair0077
    77 pair_query0077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1056 pair0077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1056 pair0077
      18 21 1 11 0
      0 0 0 0
      pair_query1056.permutations pair_query0077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1056 pair0077
        1056 77 204 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1056 pair_query0077
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 11 21
        130 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 1 21
        78 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1217 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 11 18
        78 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 1 18
        130 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1056_0139 :
    rowColumnCheck integerGrams directData pair1056 139 = true := by
  apply row_decoded_column integerGrams directData pair1056 pair0139
    139 pair_query0139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1056 pair0139
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1056 pair0139
      18 21 2 8 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1056.permutations pair_query0139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1056 pair0139
        1056 139 204 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1056 pair_query0139
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 8 21
        2 1 12 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1208 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 2 21
        206 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1214 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 8 18
        206 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 2 18
        2 1 15 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0602 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
