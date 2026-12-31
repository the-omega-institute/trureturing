/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch011.coefficient_1345_1303
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1345_1303 :
    rowColumnCheck integerGrams directData pair1345 1303 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair1303
    1303 pair_query1303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair1303
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair1303
      24 37 23 38 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1345.permutations pair_query1303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair1303
        1345 1303 43 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query1303
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 38 37
        8 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 38 23 37
        35 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1646 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 38 24
        35 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query2570
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 23 24
        8 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1345_1345 :
    rowColumnCheck integerGrams directData pair1345 1345 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair1345
    1345 pair_query1345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair1345
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair1345
      24 37 24 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1345.permutations pair_query1345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair1345
        1345 1345 43 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query1345
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 37 37
        0 0 24 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 37 24 37
        43 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1645 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 37 24
        43 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query2503
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 24 24
        0 0 37 24 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2503 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1345_1390 :
    rowColumnCheck integerGrams directData pair1345 1390 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair1390
    1390 pair_query1390.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair1390
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair1390
      24 37 25 40 0
      0 0 0 0
      pair_query1345.permutations pair_query1390.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair1390
        1345 1390 43 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query1390
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 40 37
        128 1 35 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 40 25 37
        171 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1648 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 40 24
        171 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query2704
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 25 24
        128 1 7 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0305 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1345_1430 :
    rowColumnCheck integerGrams directData pair1345 1430 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair1430
    1430 pair_query1430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair1430
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair1430
      24 37 26 39 0
      0 0 0 0
      pair_query1345.permutations pair_query1430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair1430
        1345 1430 43 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query1430
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 39 37
        136 1 25 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 39 26 37
        163 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1647 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 39 24
        163 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query2637
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 26 24
        136 1 7 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0315 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1345_1625 :
    rowColumnCheck integerGrams directData pair1345 1625 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair1625
    1625 pair_query1625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair1625
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair1625
      24 37 31 44 0
      0 0 0 0
      pair_query1345.permutations pair_query1625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair1625
        1345 1625 43 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query1625
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 44 37
        2 1 21 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0857 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 44 31 37
        41 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1652 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 44 24
        41 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query2972
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 31 24
        2 1 7 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0311 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1345_2105 :
    rowColumnCheck integerGrams directData pair1345 2105 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair2105
    2105 pair_query2105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair2105
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair2105
      24 37 48 65 0
      0 0 0 0
      pair_query1345.permutations pair_query2105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair2105
        1345 2105 43 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query2105
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 48 65 37
        51 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1656 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 48 37
        24 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1673 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 65 24
        24 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 48 24
        51 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query3240
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1345_2203 :
    rowColumnCheck integerGrams directData pair1345 2203 = true := by
  apply row_decoded_column integerGrams directData pair1345 pair2203
    2203 pair_query2203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1345 pair2203
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1345 pair2203
      24 37 55 58 0
      0 0 0 0
      pair_query1345.permutations pair_query2203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1345 pair2203
        1345 2203 43 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1345 pair_query2203
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 58 37
        25 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1663 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 55 37
        50 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1666 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 58 24
        50 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 55 24
        25 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1346_0045 :
    rowColumnCheck integerGrams directData pair1346 45 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair0045
    45 pair_query0045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair0045
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair0045
      24 38 0 45 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1346.permutations pair_query0045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair0045
        1346 45 35 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query0045
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 45 38
        42 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1608 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 0 38
        9 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1653 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 45 24
        9 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2546 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 0 24
        42 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2591 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1346_0982 :
    rowColumnCheck integerGrams directData pair1346 982 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair0982
    982 pair_query0982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair0982
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair0982
      24 38 16 46 0
      0 0 0 0
      pair_query1346.permutations pair_query0982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair0982
        1346 982 35 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query0982
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 46 38
        40 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query3120
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 46 16 38
        11 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1654 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 46 24
        11 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2562 ordered_query3106
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 46 16 24
        40 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2592 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1346_1302 :
    rowColumnCheck integerGrams directData pair1346 1302 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1302
    1302 pair_query1302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1302
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1302
      24 38 23 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1346.permutations pair_query1302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1302
        1346 1302 35 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1302
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 37 38
        8 1 15 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 37 23 38
        43 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1645 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 37 24
        43 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2569 ordered_query2503
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 23 24
        8 1 17 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0685 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1346_1346 :
    rowColumnCheck integerGrams directData pair1346 1346 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1346
    1346 pair_query1346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1346
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1346
      24 38 24 38 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1346.permutations pair_query1346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1346
        1346 1346 35 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1346
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 38 38
        0 0 24 38 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 38 24 38
        35 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1646 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 38 24
        35 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2570 ordered_query2570
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 24 24
        0 0 38 24 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2570 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1346_1389 :
    rowColumnCheck integerGrams directData pair1346 1389 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1389
    1389 pair_query1389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1389
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1389
      24 38 25 39 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1346.permutations pair_query1389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1389
        1346 1389 35 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1389
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 39 38
        128 1 35 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 39 25 38
        163 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1647 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 39 24
        163 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2571 ordered_query2637
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 25 24
        128 1 37 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2585 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1505 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1346_1431 :
    rowColumnCheck integerGrams directData pair1346 1431 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1431
    1431 pair_query1431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1431
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1431
      24 38 26 40 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1346.permutations pair_query1431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1431
        1346 1431 35 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1431
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 40 38
        136 1 25 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 40 26 38
        171 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1648 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 40 24
        171 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2572 ordered_query2704
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 26 24
        136 1 27 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2586 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1115 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1346_1472 :
    rowColumnCheck integerGrams directData pair1346 1472 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1472
    1472 pair_query1472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1472
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1472
      24 38 27 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1346.permutations pair_query1472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1472
        1346 1472 35 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1472
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 41 38
        12 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1635 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 41 27 38
        47 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1649 ordered_query1847
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 27 41 24
        47 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2573 ordered_query2771
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 27 24
        12 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2587 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1346_1512 :
    rowColumnCheck integerGrams directData pair1346 1512 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1512
    1512 pair_query1512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1512
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1512
      24 38 28 42 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1346.permutations pair_query1512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1512
        1346 1512 35 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1512
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 42 38
        76 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1636 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 42 28 38
        111 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1650 ordered_query1914
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 28 42 24
        111 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2574 ordered_query2838
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 28 24
        76 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2588 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1346_1551 :
    rowColumnCheck integerGrams directData pair1346 1551 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1551
    1551 pair_query1551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1551
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1551
      24 38 29 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1346.permutations pair_query1551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1551
        1346 1551 35 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1551
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 43 38
        72 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1637 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 43 29 38
        107 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1651 ordered_query1981
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 29 43 24
        107 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2575 ordered_query2905
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 29 24
        72 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2589 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1346_1589 :
    rowColumnCheck integerGrams directData pair1346 1589 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair1589
    1589 pair_query1589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair1589
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair1589
      24 38 30 44 0
      0 0 0 0
      pair_query1346.permutations pair_query1589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair1589
        1346 1589 35 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query1589
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 44 38
        10 2 21 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 44 30 38
        41 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1652 ordered_query2048
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 30 44 24
        41 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2576 ordered_query2972
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 30 24
        10 2 5 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1346_2086 :
    rowColumnCheck integerGrams directData pair1346 2086 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair2086
    2086 pair_query2086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair2086
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair2086
      24 38 47 65 0
      0 0 0 0
      pair_query1346.permutations pair_query2086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair2086
        1346 2086 35 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query2086
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 47 65 38
        59 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1655 ordered_query4393
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 47 38
        24 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1673 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 65 24
        24 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2593 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 65 47 24
        59 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2611 ordered_query3173
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1346_2199 :
    rowColumnCheck integerGrams directData pair1346 2199 = true := by
  apply row_decoded_column integerGrams directData pair1346 pair2199
    2199 pair_query2199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1346 pair2199
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1346 pair2199
      24 38 54 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1346.permutations pair_query2199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1346 pair2199
        1346 2199 35 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1346 pair_query2199
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 54 66 38
        57 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1662 ordered_query4460
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 66 54 38
        26 3 5 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1674 ordered_query3656
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 54 66 24
        26 3 16 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2600 ordered_query4446
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 66 54 24
        57 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2612 ordered_query3642
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
