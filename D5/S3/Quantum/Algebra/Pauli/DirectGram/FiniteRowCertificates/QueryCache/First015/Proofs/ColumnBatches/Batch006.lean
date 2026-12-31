/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch006.coefficient_0908_0752
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0908_0752 :
    rowColumnCheck integerGrams directData pair0908 752 = true := by
  apply row_decoded_column integerGrams directData pair0908 pair0752
    752 pair_query0752.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0752
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0908 pair0752
      15 23 12 26 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0908.permutations pair_query0752.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0908 pair0752
        908 752 226 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0752
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 26 23
        128 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1017 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 12 23
        98 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 26 15
        98 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 12 15
        128 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0908_0805 :
    rowColumnCheck integerGrams directData pair0908 805 = true := by
  apply row_decoded_column integerGrams directData pair0908 pair0805
    805 pair_query0805.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0805
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0908 pair0805
      15 23 13 25 0
      0 0 0 0
      pair_query0908.permutations pair_query0805.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0908 pair0805
        908 805 226 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0805
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 25 23
        136 1 33 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 13 23
        106 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1030 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 25 15
        106 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 13 15
        136 1 5 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0908_0857 :
    rowColumnCheck integerGrams directData pair0908 857 = true := by
  apply row_decoded_column integerGrams directData pair0908 pair0857
    857 pair_query0857.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0857
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0908 pair0857
      15 23 14 24 0
      0 0 0 0
      pair_query0908.permutations pair_query0857.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0908 pair0857
        908 857 226 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0857
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 24 23
        8 1 33 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 14 23
        234 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1029 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 24 15
        234 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1555 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 14 15
        8 1 5 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0908_0908 :
    rowColumnCheck integerGrams directData pair0908 908 = true := by
  apply row_decoded_column integerGrams directData pair0908 pair0908
    908 pair_query0908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0908
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0908 pair0908
      15 23 15 23 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0908.permutations pair_query0908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0908 pair0908
        908 908 226 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0908
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 23 23
        0 0 15 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 15 23
        226 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1028 ordered_query1028
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 15 23 15
        226 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1556 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 15 15
        0 0 23 15 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1556 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0908_1119 :
    rowColumnCheck integerGrams directData pair0908 1119 = true := by
  apply row_decoded_column integerGrams directData pair0908 pair1119
    1119 pair_query1119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair1119
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0908 pair1119
      15 23 19 36 0
      0 0 0 0
      pair_query0908.permutations pair_query1119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0908 pair1119
        908 1119 226 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0908 pair_query1119
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 36 23
        66 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 19 23
        160 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1041 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 36 15
        160 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 19 15
        66 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0908_1254 :
    rowColumnCheck integerGrams directData pair0908 1254 = true := by
  apply row_decoded_column integerGrams directData pair0908 pair1254
    1254 pair_query1254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair1254
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0908 pair1254
      15 23 22 33 0
      0 0 0 0
      pair_query0908.permutations pair_query1254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0908 pair1254
        908 1254 226 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0908 pair_query1254
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 33 23
        130 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1027 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 22 23
        96 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1038 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 33 15
        96 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 22 15
        130 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0909_0160 :
    rowColumnCheck integerGrams directData pair0909 160 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0160
    160 pair_query0160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0160
      15 24 2 29 0
      0 0 0 0
      pair_query0909.permutations pair_query0160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0160
        909 160 234 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0160
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 29 24
        72 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1007 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 2 24
        162 2 4 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 29 15
        162 2 19 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1610 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 2 15
        72 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0909_0409 :
    rowColumnCheck integerGrams directData pair0909 409 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0409
    409 pair_query0409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0409
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0409
      15 24 6 28 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0909.permutations pair_query0409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0409
        909 409 234 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0409
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 28 24
        76 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 28 6 24
        166 3 6 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1033 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 28 15
        166 3 10 12 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1891
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 6 15
        76 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0909_0642 :
    rowColumnCheck integerGrams directData pair0909 642 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0642
    642 pair_query0642.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0642
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0642
      15 24 10 27 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0909.permutations pair_query0642.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0642
        909 642 234 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0642
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 27 24
        12 2 27 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1015 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 10 24
        230 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1032 ordered_query0694
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 10 27 15
        230 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1618 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 10 15
        12 2 3 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0909_0751 :
    rowColumnCheck integerGrams directData pair0909 751 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0751
    751 pair_query0751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0751
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0751
      15 24 12 25 0
      0 0 0 0
      pair_query0909.permutations pair_query0751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0751
        909 751 234 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0751
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 25 24
        128 1 13 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 12 24
        106 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1030 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 25 15
        106 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1620 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 12 15
        128 1 35 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1403 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0909_0806 :
    rowColumnCheck integerGrams directData pair0909 806 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0806
    806 pair_query0806.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0806
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0806
      15 24 13 26 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0909.permutations pair_query0806.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0806
        909 806 234 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0806
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 26 24
        136 1 33 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 13 24
        98 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 26 15
        98 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 13 15
        136 1 25 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1023 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0909_0856 :
    rowColumnCheck integerGrams directData pair0909 856 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0856
    856 pair_query0856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0856
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0856
      15 24 14 23 0
      0 0 0 0
      pair_query0909.permutations pair_query0856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0856
        909 856 234 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0856
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 23 24
        8 1 33 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 14 24
        226 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1028 ordered_query0962
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 14 23 15
        226 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1622 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 14 15
        8 1 15 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0623 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0909_0909 :
    rowColumnCheck integerGrams directData pair0909 909 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair0909
    909 pair_query0909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0909
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair0909
      15 24 15 24 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0909.permutations pair_query0909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair0909
        909 909 234 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0909
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 24 24
        0 0 15 24 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 15 24
        234 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1029 ordered_query1029
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 15 24 15
        234 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1623 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 15 15
        0 0 24 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1623 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0909_1071 :
    rowColumnCheck integerGrams directData pair0909 1071 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair1071
    1071 pair_query1071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair1071
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair1071
      15 24 18 36 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0909.permutations pair_query1071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair1071
        909 1071 234 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query1071
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 18 36 24
        74 3 4 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1023 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 18 24
        160 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1041 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 36 15
        160 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1626 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 18 15
        74 3 14 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1644 ordered_query1221
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0909_1253 :
    rowColumnCheck integerGrams directData pair0909 1253 = true := by
  apply row_decoded_column integerGrams directData pair0909 pair1253
    1253 pair_query1253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair1253
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0909 pair1253
      15 24 22 32 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0909.permutations pair_query1253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0909 pair1253
        909 1253 234 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0909 pair_query1253
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 32 24
        130 2 4 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1027 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 32 22 24
        104 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1037 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 32 15
        104 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1630 ordered_query2159
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 22 15
        130 2 23 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1640 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0910_0095 :
    rowColumnCheck integerGrams directData pair0910 95 = true := by
  apply row_decoded_column integerGrams directData pair0910 pair0095
    95 pair_query0095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0095
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0910 pair0095
      15 25 1 29 0
      0 0 0 0
      pair_query0910.permutations pair_query0095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0910 pair0095
        910 95 106 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0095
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 29 25
        200 2 19 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 1 25
        162 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query0092
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 1 29 15
        162 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1676 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 1 15
        200 2 3 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0910_0348 :
    rowColumnCheck integerGrams directData pair0910 348 = true := by
  apply row_decoded_column integerGrams directData pair0910 pair0348
    348 pair_query0348.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0348
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0910 pair0348
      15 25 5 28 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0910.permutations pair_query0348.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0910 pair0348
        910 348 106 3 4 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0348
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 28 25
        204 2 27 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1010 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 28 5 25
        166 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1033 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 28 15
        166 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1680 ordered_query1891
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 5 15
        204 2 3 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0910_0585 :
    rowColumnCheck integerGrams directData pair0910 585 = true := by
  apply row_decoded_column integerGrams directData pair0910 pair0585
    585 pair_query0585.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0585
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0910 pair0585
      15 25 9 27 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0910.permutations pair_query0585.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0910 pair0585
        910 585 106 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0585
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 27 25
        140 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 9 25
        230 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query0628
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 9 27 15
        230 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1684 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 9 15
        140 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0910_0750 :
    rowColumnCheck integerGrams directData pair0910 750 = true := by
  apply row_decoded_column integerGrams directData pair0910 pair0750
    750 pair_query0750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0750
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0910 pair0750
      15 25 12 24 0
      0 0 0 0
      pair_query0910.permutations pair_query0750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0910 pair0750
        910 750 106 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0750
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 24 25
        128 1 13 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 12 25
        234 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1029 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 24 15
        234 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1687 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 12 15
        128 1 25 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1003 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0910_0803 :
    rowColumnCheck integerGrams directData pair0910 803 = true := by
  apply row_decoded_column integerGrams directData pair0910 pair0803
    803 pair_query0803.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0803
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0910 pair0803
      15 25 13 23 0
      0 0 0 0
      pair_query0910.permutations pair_query0803.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0910 pair0803
        910 803 106 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0803
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 23 25
        136 1 33 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 13 25
        226 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1028 ordered_query0896
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 13 23 15
        226 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1688 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 13 15
        136 1 15 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0623 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
