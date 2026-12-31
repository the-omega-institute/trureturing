/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch009.coefficient_0959_2077
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0959_2077 :
    rowColumnCheck integerGrams directData pair0959 2077 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair2077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair2077
      16 23 47 56 0
      0 0 0 0
      pair_query0959.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair2077
        959 2077 32 1 10 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 47 56 23
        19 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1119 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 47 23
        51 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1128 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 56 16
        51 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 47 16
        19 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3165
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_2188 :
    rowColumnCheck integerGrams directData pair0959 2188 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair2188
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair2188
      16 23 54 55 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair2188
        959 2188 32 1 10 18 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 55 23
        17 1 7 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1126 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 54 23
        49 2 9 19 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1127 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 55 16
        49 2 8 18 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 54 16
        17 1 8 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0337 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_2232 :
    rowColumnCheck integerGrams directData pair0959 2232 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair2232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair2232
      16 23 57 66 0
      0 0 0 0
      pair_query0959.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair2232
        959 2232 32 1 10 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 66 23
        18 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 57 23
        50 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 66 16
        50 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 57 16
        18 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_2273 :
    rowColumnCheck integerGrams directData pair0959 2273 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair2273
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair2273
      16 23 64 65 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair2273
        959 2273 32 1 10 19 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 65 23
        16 1 7 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1136 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 64 23
        48 2 9 19 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1137 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 65 16
        48 2 8 18 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1605 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 64 16
        16 1 8 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1606 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0337 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0960_0031 :
    rowColumnCheck integerGrams directData pair0960 31 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0031
    31 pair_query0031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0031
      16 24 0 31 0
      0 0 0 0
      pair_query0960.permutations pair_query0031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0031
        960 31 40 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0031
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 31 24
        2 1 10 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 0 24
        42 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 31 16
        42 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1608 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 0 16
        2 1 21 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_0096 :
    rowColumnCheck integerGrams directData pair0960 96 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0096
    96 pair_query0096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0096
      16 24 1 30 0
      0 0 0 0
      pair_query0960.permutations pair_query0096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0096
        960 96 40 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 30 24
        10 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 1 24
        34 1 20 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 30 16
        34 1 11 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 1 16
        10 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_0164 :
    rowColumnCheck integerGrams directData pair0960 164 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0164
    164 pair_query0164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0164
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0164
      16 24 2 33 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0960.permutations pair_query0164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0164
        960 164 40 2 11 8 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0164
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 33 24
        138 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 2 24
        162 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 33 16
        162 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1610 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 2 16
        138 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0960_0227 :
    rowColumnCheck integerGrams directData pair0960 227 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0227
    227 pair_query0227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0227
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0227
      16 24 3 32 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0960.permutations pair_query0227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0227
        960 227 40 2 11 9 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0227
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 32 24
        130 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1075 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 3 24
        170 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1104 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 32 16
        170 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1611 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 3 16
        130 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1640 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0960_0354 :
    rowColumnCheck integerGrams directData pair0960 354 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0354
    354 pair_query0354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0354
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0354
      16 24 5 34 0
      0 0 0 0
      pair_query0960.permutations pair_query0354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0354
        960 354 40 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0354
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 34 24
        14 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1077 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 5 24
        38 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 34 16
        38 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 5 16
        14 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_0593 :
    rowColumnCheck integerGrams directData pair0960 593 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0593
    593 pair_query0593.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0593
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0593
      16 24 9 35 0
      0 0 0 0
      pair_query0960.permutations pair_query0593.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0593
        960 593 40 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0593
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 35 24
        78 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1081 ordered_query2369
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 9 24
        102 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 35 16
        102 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 35 9 16
        78 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1643 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_0816 :
    rowColumnCheck integerGrams directData pair0960 816 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0816
    816 pair_query0816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0816
      16 24 13 36 0
      0 0 0 0
      pair_query0960.permutations pair_query0816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0816
        960 816 40 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0816
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 36 24
        74 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 13 24
        98 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1108 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 36 16
        98 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 13 16
        74 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1644 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_0960 :
    rowColumnCheck integerGrams directData pair0960 960 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair0960
    960 pair_query0960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair0960
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair0960
      16 24 16 24 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0960.permutations pair_query0960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair0960
        960 960 40 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query0960
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 24 24
        0 0 16 24 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 16 24
        40 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 24 16
        40 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 16 16
        0 0 24 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1624 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0960_1009 :
    rowColumnCheck integerGrams directData pair0960 1009 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair1009
    1009 pair_query1009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair1009
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair1009
      16 24 17 23 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0960.permutations pair_query1009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair1009
        960 1009 40 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query1009
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 23 24
        8 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 17 24
        32 1 30 31 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1095 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 23 16
        32 1 21 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1625 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 17 16
        8 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0960_1061 :
    rowColumnCheck integerGrams directData pair0960 1061 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair1061
    1061 pair_query1061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair1061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair1061
      16 24 18 26 0
      0 0 0 0
      pair_query0960.permutations pair_query1061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair1061
        960 1061 40 2 11 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query1061
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 26 24
        136 1 4 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 18 24
        160 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 26 16
        160 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1626 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 18 16
        136 1 25 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_1108 :
    rowColumnCheck integerGrams directData pair0960 1108 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair1108
    1108 pair_query1108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair1108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair1108
      16 24 19 25 0
      0 0 0 0
      pair_query0960.permutations pair_query1108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair1108
        960 1108 40 2 11 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query1108
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 25 24
        128 1 4 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 19 24
        168 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 25 16
        168 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1627 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 19 16
        128 1 35 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_1851 :
    rowColumnCheck integerGrams directData pair0960 1851 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair1851
    1851 pair_query1851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair1851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair1851
      16 24 38 46 0
      0 0 0 0
      pair_query0960.permutations pair_query1851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair1851
        960 1851 40 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query1851
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 38 46 24
        11 3 1 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1110 ordered_query3106
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 38 24
        35 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query2570
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 38 46 16
        35 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1646 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 46 38 16
        11 3 5 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1654 ordered_query2562
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_2096 :
    rowColumnCheck integerGrams directData pair0960 2096 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair2096
    2096 pair_query2096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair2096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair2096
      16 24 48 56 0
      0 0 0 0
      pair_query0960.permutations pair_query2096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair2096
        960 2096 40 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query2096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 48 56 24
        27 3 1 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1120 ordered_query3776
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 48 24
        51 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1128 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 56 16
        51 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1656 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 56 48 16
        27 3 5 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1664 ordered_query3232
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0960_2241 :
    rowColumnCheck integerGrams directData pair0960 2241 = true := by
  apply row_decoded_column integerGrams directData pair0960 pair2241
    2241 pair_query2241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0960 pair2241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0960 pair2241
      16 24 58 66 0
      0 0 0 0
      pair_query0960.permutations pair_query2241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0960 pair2241
        960 2241 40 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0960 pair_query2241
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 66 24
        26 3 1 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1130 ordered_query4446
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 58 24
        50 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 66 16
        50 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1666 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 66 58 16
        26 3 5 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1674 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0961_0032 :
    rowColumnCheck integerGrams directData pair0961 32 = true := by
  apply row_decoded_column integerGrams directData pair0961 pair0032
    32 pair_query0032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0961 pair0032
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0961 pair0032
      16 25 0 32 0
      0 0 0 0
      pair_query0961.permutations pair_query0032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0961 pair0032
        961 32 168 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0961 pair_query0032
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 32 25
        2 1 10 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 0 25
        170 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 32 16
        170 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1675 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 0 16
        2 1 22 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
