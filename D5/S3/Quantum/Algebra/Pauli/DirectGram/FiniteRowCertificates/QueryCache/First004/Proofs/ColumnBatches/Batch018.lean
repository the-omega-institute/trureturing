/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch018
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch018.coefficient_0283_1162
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0283_1162 :
    rowColumnCheck integerGrams directData pair0283 1162 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair1162
    1162 pair_query1162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair1162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair1162
      4 25 20 32 0
      0 0 0 0
      pair_query0283.permutations pair_query1162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair1162
        283 1162 174 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query1162
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 32 25
        2 1 4 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 20 25
        172 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 32 4
        172 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 20 4
        2 1 22 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0222 :
    rowColumnCheck integerGrams directData pair0284 222 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0222
    222 pair_query0222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0222
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0222
      4 26 3 27 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0284.permutations pair_query0222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0222
        284 222 166 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0222
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 27 26
        132 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 3 26
        34 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 27 4
        34 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 3 4
        132 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0284_0284 :
    rowColumnCheck integerGrams directData pair0284 284 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0284
    284 pair_query0284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0284
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0284
      4 26 4 26 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0284.permutations pair_query0284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0284
        284 284 166 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0284
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 26 26
        0 0 4 26 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 4 26
        166 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0294
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 4 26 4
        166 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1746 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 4 4
        0 0 26 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1746 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0284_0345 :
    rowColumnCheck integerGrams directData pair0284 345 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0345
    345 pair_query0345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0345
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0345
      4 26 5 25 0
      0 0 0 0
      pair_query0284.permutations pair_query0345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0345
        284 345 166 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0345
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 25 26
        8 1 1 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 5 26
        174 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0361
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 5 25 4
        174 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1747 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 5 4
        8 1 35 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0405 :
    rowColumnCheck integerGrams directData pair0284 405 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0405
    405 pair_query0405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0405
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0405
      4 26 6 24 0
      0 0 0 0
      pair_query0284.permutations pair_query0405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0405
        284 405 166 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0405
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 24 26
        136 1 1 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 6 26
        46 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0428
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 6 24 4
        46 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1748 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 6 4
        136 1 35 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0464 :
    rowColumnCheck integerGrams directData pair0284 464 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0464
    464 pair_query0464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0464
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0464
      4 26 7 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0284.permutations pair_query0464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0464
        284 464 166 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0464
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 23 26
        128 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 7 26
        38 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 23 4
        38 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 7 4
        128 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0284_0700 :
    rowColumnCheck integerGrams directData pair0284 700 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0700
    700 pair_query0700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0700
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0700
      4 26 11 29 0
      0 0 0 0
      pair_query0284.permutations pair_query0700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0700
        284 700 166 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0700
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 29 26
        192 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 11 26
        102 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 29 4
        102 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 11 4
        192 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0913 :
    rowColumnCheck integerGrams directData pair0284 913 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0913
    913 pair_query0913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0913
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0913
      4 26 15 28 0
      0 0 0 0
      pair_query0284.permutations pair_query0913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0913
        284 913 166 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0913
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 28 26
        196 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 15 26
        98 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 28 4
        98 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 15 4
        196 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_1117 :
    rowColumnCheck integerGrams directData pair0284 1117 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair1117
    1117 pair_query1117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair1117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair1117
      4 26 19 34 0
      0 0 0 0
      pair_query0284.permutations pair_query1117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair1117
        284 1117 166 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query1117
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 34 26
        134 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 19 26
        32 1 4 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 34 4
        32 1 23 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 19 4
        134 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1776 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_1163 :
    rowColumnCheck integerGrams directData pair0284 1163 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair1163
    1163 pair_query1163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair1163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair1163
      4 26 20 33 0
      0 0 0 0
      pair_query0284.permutations pair_query1163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair1163
        284 1163 166 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query1163
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 33 26
        2 1 4 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 20 26
        164 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 33 4
        164 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1762 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 20 4
        2 1 23 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_0023 :
    rowColumnCheck integerGrams directData pair0285 23 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0023
      4 27 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0285.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0023
        285 23 34 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 23 27
        4 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 0 27
        38 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 23 4
        38 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 0 4
        4 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0285_0090 :
    rowColumnCheck integerGrams directData pair0285 90 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0090
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0090
      4 27 1 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0090
        285 90 34 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 24 27
        12 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 1 27
        46 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 24 4
        46 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1810 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 1 4
        12 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_0156 :
    rowColumnCheck integerGrams directData pair0285 156 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0156
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0156
      4 27 2 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0156
        285 156 34 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 25 27
        140 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 2 27
        174 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 25 4
        174 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1811 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 2 4
        140 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_0221 :
    rowColumnCheck integerGrams directData pair0285 221 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0221
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0221
      4 27 3 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0221
        285 221 34 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 26 27
        132 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 3 27
        166 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0228
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 3 26 4
        166 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1812 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 3 4
        132 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_0285 :
    rowColumnCheck integerGrams directData pair0285 285 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0285
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0285
      4 27 4 27 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0285.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0285
        285 285 34 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 27 27
        0 0 4 27 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 4 27
        34 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 27 4
        34 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1813 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 4 4
        0 0 27 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1813 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0285_0528 :
    rowColumnCheck integerGrams directData pair0285 528 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0528
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0528
      4 27 8 28 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0285.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0528
        285 528 34 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 28 27
        64 1 30 25 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 8 27
        98 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 28 4
        98 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1817 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 8 4
        64 1 35 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1420 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0285_0755 :
    rowColumnCheck integerGrams directData pair0285 755 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0755
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0755
      4 27 12 29 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0285.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0755
        285 755 34 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 29 27
        68 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 12 27
        102 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 29 4
        102 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1821 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 12 4
        68 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0285_0966 :
    rowColumnCheck integerGrams directData pair0285 966 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0966
      4 27 16 30 0
      0 0 0 0
      pair_query0285.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0966
        285 966 34 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 30 27
        6 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 16 27
        36 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 30 4
        36 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 16 4
        6 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1017 :
    rowColumnCheck integerGrams directData pair0285 1017 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1017
      4 27 17 31 0
      0 0 0 0
      pair_query0285.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1017
        285 1017 34 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 31 27
        14 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 17 27
        44 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query1166
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 17 31 4
        44 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1826 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 17 4
        14 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
