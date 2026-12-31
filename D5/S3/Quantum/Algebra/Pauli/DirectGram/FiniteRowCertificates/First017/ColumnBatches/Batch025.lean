/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch025
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch025.coefficient_1044_1238
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1044_1238 :
    rowColumnCheck integerGrams directData pair1044 1238 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair1238
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair1238
      17 58 21 62 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1044.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair1238
        1044 1238 18 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 62 58
        76 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1160 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 62 21 58
        94 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1201 ordered_query1465
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 21 62 17
        94 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3907 ordered_query4171
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 21 17
        76 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3948 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1044_1284 :
    rowColumnCheck integerGrams directData pair1044 1284 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair1284
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair1284
      17 58 22 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1044.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair1284
        1044 1284 18 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 63 58
        72 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1161 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 63 22 58
        90 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1202 ordered_query1532
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 22 63 17
        90 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3908 ordered_query4238
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 22 17
        72 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3949 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1044_1331 :
    rowColumnCheck integerGrams directData pair1044 1331 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair1331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair1331
      17 58 23 66 0
      0 0 0 0
      pair_query1044.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair1331
        1044 1331 18 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 66 58
        40 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 66 23 58
        58 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1205 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 66 17
        58 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query4439
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 23 17
        40 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1044_1610 :
    rowColumnCheck integerGrams directData pair1044 1610 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair1610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair1610
      17 58 30 65 0
      0 0 0 0
      pair_query1044.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair1610
        1044 1610 18 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 65 58
        42 2 21 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 65 30 58
        56 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1204 ordered_query2068
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 30 65 17
        56 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3916 ordered_query4372
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 30 17
        42 2 7 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0220 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1044_1830 :
    rowColumnCheck integerGrams directData pair1044 1830 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair1830
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair1830
      17 58 37 54 0
      0 0 0 0
      pair_query1044.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair1830
        1044 1830 18 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 37 54 58
        11 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1176 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 54 37 58
        25 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1193 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 54 17
        25 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query3635
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 37 17
        11 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query2496
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1044_2005 :
    rowColumnCheck integerGrams directData pair1044 2005 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair2005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair2005
      17 58 44 47 0
      0 0 0 0
      pair_query1044.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair2005
        1044 2005 18 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 44 47 58
        9 2 5 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1183 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 47 44 58
        27 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1186 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 47 17
        27 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query3166
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 44 17
        9 2 25 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query2965
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1044_2036 :
    rowColumnCheck integerGrams directData pair1044 2036 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair2036
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair2036
      17 58 45 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1044.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair2036
        1044 2036 18 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 45 56 58
        41 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1184 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 56 45 58
        59 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1195 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 56 17
        59 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3931 ordered_query3769
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 45 17
        41 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3942 ordered_query3032
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1044_2056 :
    rowColumnCheck integerGrams directData pair1044 2056 = true := by
  apply row_decoded_column integerGrams directData pair1044 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1044 pair2056
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1044 pair2056
      17 58 46 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1044.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1044 pair2056
        1044 2056 18 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1044 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 46 55 58
        43 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1185 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 55 46 58
        57 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1194 ordered_query3140
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 46 55 17
        57 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3932 ordered_query3702
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 46 17
        43 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query3099
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1045_0259 :
    rowColumnCheck integerGrams directData pair1045 259 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair0259
    259 pair_query0259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair0259
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair0259
      17 59 3 64 0
      0 0 0 0
      pair_query1045.permutations pair_query0259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair0259
        1045 259 146 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query0259
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 64 59
        138 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1142 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 3 59
        24 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1203 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 64 17
        24 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 3 17
        138 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1045_0996 :
    rowColumnCheck integerGrams directData pair1045 996 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair0996
    996 pair_query0996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair0996
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair0996
      17 59 16 60 0
      0 0 0 0
      pair_query1045.permutations pair_query0996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair0996
        1045 996 146 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query0996
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 60 59
        8 1 14 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 60 16 59
        154 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1199 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 60 17
        154 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query4037
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 16 17
        8 1 29 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1045_1045 :
    rowColumnCheck integerGrams directData pair1045 1045 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair1045
    1045 pair_query1045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair1045
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair1045
      17 59 17 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1045.permutations pair_query1045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair1045
        1045 1045 146 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query1045
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 59 59
        0 0 17 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 59 17 59
        146 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1198 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 59 17
        146 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query3970
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 17 17
        0 0 59 17 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3970 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1045_1093 :
    rowColumnCheck integerGrams directData pair1045 1093 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair1093
    1093 pair_query1093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair1093
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair1093
      17 59 18 58 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1045.permutations pair_query1093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair1093
        1045 1093 146 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query1093
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 58 59
        128 1 34 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 58 18 59
        18 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1197 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 58 17
        18 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query3903
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 18 17
        128 1 29 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1184 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1045_1140 :
    rowColumnCheck integerGrams directData pair1045 1140 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair1140
    1140 pair_query1140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair1140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair1140
      17 59 19 57 0
      0 0 0 0
      pair_query1045.permutations pair_query1140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair1140
        1045 1140 146 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query1140
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 57 59
        136 1 24 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 57 19 59
        26 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1196 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 57 17
        26 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query3836
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 19 17
        136 1 19 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0794 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1045_1457 :
    rowColumnCheck integerGrams directData pair1045 1457 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair1457
    1457 pair_query1457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair1457
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair1457
      17 59 26 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1045.permutations pair_query1457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair1457
        1045 1457 146 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query1457
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 66 59
        168 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 66 26 59
        58 3 5 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1205 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 66 17
        58 3 9 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3979 ordered_query4439
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 26 17
        168 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1045_1715 :
    rowColumnCheck integerGrams directData pair1045 1715 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair1715
    1715 pair_query1715.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair1715
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair1715
      17 59 33 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1045.permutations pair_query1715.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair1715
        1045 1715 146 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query1715
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 65 59
        170 2 22 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1172 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 65 33 59
        56 3 6 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1204 ordered_query2270
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 33 65 17
        56 3 9 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3986 ordered_query4372
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 33 17
        170 2 7 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4018 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1045_1914 :
    rowColumnCheck integerGrams directData pair1045 1914 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair1914
    1914 pair_query1914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair1914
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair1914
      17 59 40 54 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1045.permutations pair_query1914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair1914
        1045 1914 146 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query1914
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 40 54 59
        139 3 3 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1179 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 54 40 59
        25 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1193 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 54 17
        25 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3993 ordered_query3635
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 40 17
        139 3 16 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4007 ordered_query2697
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1045_2008 :
    rowColumnCheck integerGrams directData pair1045 2008 = true := by
  apply row_decoded_column integerGrams directData pair1045 pair2008
    2008 pair_query2008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1045 pair2008
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1045 pair2008
      17 59 44 50 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1045.permutations pair_query2008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1045 pair2008
        1045 2008 146 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1045 pair_query2008
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 44 50 59
        9 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1183 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 50 44 59
        155 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1189 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 50 17
        155 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query3367
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 44 17
        9 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query2965
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1046_0195 :
    rowColumnCheck integerGrams directData pair1046 195 = true := by
  apply row_decoded_column integerGrams directData pair1046 pair0195
    195 pair_query0195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1046 pair0195
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1046 pair0195
      17 60 2 64 0
      0 0 0 0
      pair_query1046.permutations pair_query0195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1046 pair0195
        1046 195 154 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1046 pair_query0195
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 64 60
        130 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1141 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 2 60
        24 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1203 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 64 17
        24 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 2 17
        130 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1046_0995 :
    rowColumnCheck integerGrams directData pair1046 995 = true := by
  apply row_decoded_column integerGrams directData pair1046 pair0995
    995 pair_query0995.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1046 pair0995
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1046 pair0995
      17 60 16 59 0
      0 0 0 0
      pair_query1046.permutations pair_query0995.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1046 pair0995
        1046 995 154 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1046 pair_query0995
        holo_map154 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 59 60
        8 1 14 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 59 16 60
        146 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1198 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 59 17
        146 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query3970
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 16 17
        8 1 39 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1564 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
