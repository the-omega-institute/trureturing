/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch007.coefficient_1382_0278
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1382_0278 :
    rowColumnCheck integerGrams directData pair1382 278 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair0278
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair0278
      25 32 4 20 0
      0 0 0 0
      pair_query1382.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair0278
        1382 278 2 1 12 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 20 32
        174 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1372
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 4 32
        172 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 20 25
        172 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 20 4 25
        174 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2164 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1382_0521 :
    rowColumnCheck integerGrams directData pair1382 521 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair0521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair0521
      25 32 8 21 0
      0 0 0 0
      pair_query1382.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair0521
        1382 521 2 1 12 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 21 32
        238 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1683 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 8 32
        236 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 21 25
        236 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 8 25
        238 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2165 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1382_0748 :
    rowColumnCheck integerGrams directData pair1382 748 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair0748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair0748
      25 32 12 22 0
      0 0 0 0
      pair_query1382.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair0748
        1382 748 2 1 12 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 22 32
        234 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1687 ordered_query1506
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 12 32
        232 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1697 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 22 25
        232 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2156 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 22 12 25
        234 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2166 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1382_1295 :
    rowColumnCheck integerGrams directData pair1382 1295 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1295
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1295
      25 32 23 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1382.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1295
        1382 1295 2 1 12 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 30 32
        136 1 15 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 23 32
        138 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1705 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 30 25
        138 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2167 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 23 25
        136 1 16 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2174 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0645 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1382_1339 :
    rowColumnCheck integerGrams directData pair1382 1339 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1339
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1339
      25 32 24 31 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1382.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1339
        1382 1339 2 1 12 11 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 31 32
        128 1 25 36 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 24 32
        130 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1706 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 31 25
        130 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2168 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 24 25
        128 1 26 35 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1075 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1382_1382 :
    rowColumnCheck integerGrams directData pair1382 1382 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1382
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1382
      25 32 25 32 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1382.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1382
        1382 1382 2 1 12 12 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 32 32
        0 0 25 32 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 25 32
        2 1 22 22 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 32 25
        2 1 32 32 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 25 25
        0 0 32 25 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2169 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1382_1424 :
    rowColumnCheck integerGrams directData pair1382 1424 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1424
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1424
      25 32 26 33 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1382.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1424
        1382 1424 2 1 12 13 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 33 32
        8 1 25 36 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 26 32
        10 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1708 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 33 25
        10 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2170 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 26 25
        8 1 26 35 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1075 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1382_1465 :
    rowColumnCheck integerGrams directData pair1382 1465 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1465
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1465
      25 32 27 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1382.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1465
        1382 1465 2 1 12 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 34 32
        140 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1702 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 27 32
        142 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1709 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 34 25
        142 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2171 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 27 25
        140 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2178 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1382_1505 :
    rowColumnCheck integerGrams directData pair1382 1505 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1505
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1505
      25 32 28 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1382.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1505
        1382 1505 2 1 12 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 35 32
        204 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1703 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 35 28 32
        206 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1710 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 35 25
        206 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2172 ordered_query2370
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 28 25
        204 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2179 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1382_1544 :
    rowColumnCheck integerGrams directData pair1382 1544 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1544
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1544
      25 32 29 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1382.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1544
        1382 1544 2 1 12 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 36 32
        200 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1704 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 36 29 32
        202 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1711 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 36 25
        202 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2173 ordered_query2437
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 29 25
        200 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2180 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1382_1820 :
    rowColumnCheck integerGrams directData pair1382 1820 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair1820
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair1820
      25 32 37 44 0
      0 0 0 0
      pair_query1382.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair1820
        1382 1820 2 1 12 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 37 44 32
        171 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1712 ordered_query2980
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 44 37 32
        169 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1719 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 44 25
        169 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2181 ordered_query2973
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 44 37 25
        171 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2188 ordered_query2504
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1382_2026 :
    rowColumnCheck integerGrams directData pair1382 2026 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair2026
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair2026
      25 32 45 46 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1382.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair2026
        1382 2026 2 1 12 17 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 45 46 32
        137 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1720 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 46 45 32
        139 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1721 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 46 25
        139 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2189 ordered_query3107
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 45 25
        137 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2190 ordered_query3040
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1382_2075 :
    rowColumnCheck integerGrams directData pair1382 2075 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair2075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair2075
      25 32 47 54 0
      0 0 0 0
      pair_query1382.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair2075
        1382 2075 2 1 12 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 47 54 32
        187 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1722 ordered_query3650
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 54 47 32
        185 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1729 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 54 25
        185 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3643
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 54 47 25
        187 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2198 ordered_query3174
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1382_2201 :
    rowColumnCheck integerGrams directData pair1382 2201 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair2201
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair2201
      25 32 55 56 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1382.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair2201
        1382 2201 2 1 12 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 56 32
        153 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1730 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 56 55 32
        155 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1731 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 56 25
        155 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3777
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 55 25
        153 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1382_2230 :
    rowColumnCheck integerGrams directData pair1382 2230 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair2230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair2230
      25 32 57 64 0
      0 0 0 0
      pair_query1382.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair2230
        1382 2230 2 1 12 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 57 64 32
        186 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1732 ordered_query4320
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 64 57 32
        184 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1739 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 64 25
        184 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2201 ordered_query4313
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 64 57 25
        186 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2208 ordered_query3844
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1382_2276 :
    rowColumnCheck integerGrams directData pair1382 2276 = true := by
  apply row_decoded_column integerGrams directData pair1382 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1382 pair2276
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1382 pair2276
      25 32 65 66 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1382.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1382 pair2276
        1382 2276 2 1 12 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1382 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 66 32
        152 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1740 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 66 65 32
        154 3 5 12 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1741 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 66 25
        154 3 6 13 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2209 ordered_query4447
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 65 25
        152 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2210 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1383_0017 :
    rowColumnCheck integerGrams directData pair1383 17 = true := by
  apply row_decoded_column integerGrams directData pair1383 pair0017
    17 pair_query0017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1383 pair0017
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1383 pair0017
      25 33 0 17 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1383.permutations pair_query0017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1383 pair0017
        1383 17 10 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1383 pair_query0017
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 17 33
        170 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1675 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 17 0 33
        160 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1692 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 17 25
        160 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query1164
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 0 25
        170 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2228 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1383_0082 :
    rowColumnCheck integerGrams directData pair1383 82 = true := by
  apply row_decoded_column integerGrams directData pair1383 pair0082
    82 pair_query0082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1383 pair0082
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1383 pair0082
      25 33 1 16 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1383.permutations pair_query0082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1383 pair0082
        1383 82 10 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1383 pair_query0082
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 1 16 33
        162 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1676 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 1 33
        168 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1691 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 16 25
        168 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2212 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 1 25
        162 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2227 ordered_query0092
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1383_0150 :
    rowColumnCheck integerGrams directData pair1383 150 = true := by
  apply row_decoded_column integerGrams directData pair1383 pair0150
    150 pair_query0150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1383 pair0150
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1383 pair0150
      25 33 2 19 0
      0 0 0 0
      pair_query1383.permutations pair_query0150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1383 pair0150
        1383 150 10 2 12 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1383 pair_query0150
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 19 33
        34 1 12 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1677 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 2 33
        40 2 22 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 19 25
        40 2 19 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 2 25
        34 1 33 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
