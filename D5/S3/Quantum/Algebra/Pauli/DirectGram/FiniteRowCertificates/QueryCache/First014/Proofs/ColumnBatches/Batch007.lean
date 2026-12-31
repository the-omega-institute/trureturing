/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch007.coefficient_0856_0409
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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

theorem coefficient_0856_0409 :
    rowColumnCheck integerGrams directData pair0856 409 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0409
    409 pair_query0409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0409
      14 23 6 28 0
      0 0 0 0
      pair_query0856.permutations pair_query0409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0409
        856 409 234 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0409
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 28 23
        68 1 32 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 28 6 23
        174 3 6 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0966 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 28 14
        174 3 7 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1547 ordered_query1890
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 6 14
        68 1 5 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0856_0642 :
    rowColumnCheck integerGrams directData pair0856 642 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0642
    642 pair_query0642.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0642
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0642
      14 23 10 27 0
      0 0 0 0
      pair_query0856.permutations pair_query0642.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0642
        856 642 234 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0642
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 27 23
        4 1 32 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0948 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 10 23
        238 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0965 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 27 14
        238 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1551 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 10 14
        4 1 5 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0856_0751 :
    rowColumnCheck integerGrams directData pair0856 751 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0751
    751 pair_query0751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0751
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0751
      14 23 12 25 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0856.permutations pair_query0751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0751
        856 751 234 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0751
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 25 23
        136 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0950 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 12 23
        98 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 25 14
        98 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 12 14
        136 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0856_0806 :
    rowColumnCheck integerGrams directData pair0856 806 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0806
    806 pair_query0806.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0806
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0806
      14 23 13 26 0
      0 0 0 0
      pair_query0856.permutations pair_query0806.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0806
        856 806 234 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0806
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 26 23
        128 1 23 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0935 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 26 13 23
        106 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0964 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 26 14
        106 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query1756
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 13 14
        128 1 5 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0233 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0856_0856 :
    rowColumnCheck integerGrams directData pair0856 856 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0856
    856 pair_query0856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0856
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0856
      14 23 14 23 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0856.permutations pair_query0856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0856
        856 856 234 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0856
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 23 23
        0 0 14 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0952 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0961 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 23 14 23
        234 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0961 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 23 14
        234 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1555 ordered_query1555
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 14 14
        0 0 23 14 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1555 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0856_0909 :
    rowColumnCheck integerGrams directData pair0856 909 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0909
    909 pair_query0909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0909
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0909
      14 23 15 24 0
      0 0 0 0
      pair_query0856.permutations pair_query0909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0909
        856 909 234 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0909
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 24 23
        8 1 23 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0935 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 24 15 23
        226 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0962 ordered_query1028
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 15 24 14
        226 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1556 ordered_query1622
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 15 14
        8 1 5 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0233 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0856_1071 :
    rowColumnCheck integerGrams directData pair0856 1071 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair1071
    1071 pair_query1071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair1071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair1071
      14 23 18 36 0
      0 0 0 0
      pair_query0856.permutations pair_query1071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair1071
        856 1071 234 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query1071
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 18 36 23
        66 2 3 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0956 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 18 23
        168 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0974 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 36 14
        168 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 18 14
        66 2 20 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query1220
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0856_1253 :
    rowColumnCheck integerGrams directData pair0856 1253 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair1253
    1253 pair_query1253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair1253
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair1253
      14 23 22 32 0
      0 0 0 0
      pair_query0856.permutations pair_query1253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair1253
        856 1253 234 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query1253
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 32 23
        138 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0960 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 22 23
        96 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 32 14
        96 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 22 14
        138 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0857_0224 :
    rowColumnCheck integerGrams directData pair0857 224 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0224
    224 pair_query0224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0224
      14 24 3 29 0
      0 0 0 0
      pair_query0857.permutations pair_query0224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0224
        857 224 226 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0224
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 29 24
        72 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 3 24
        170 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0967 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 29 14
        170 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1611 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 3 14
        72 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0857_0469 :
    rowColumnCheck integerGrams directData pair0857 469 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0469
    469 pair_query0469.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0469
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0469
      14 24 7 28 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0857.permutations pair_query0469.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0469
        857 469 226 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0469
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 28 24
        76 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 28 7 24
        174 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0966 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 28 14
        174 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1890
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 7 14
        76 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0857_0698 :
    rowColumnCheck integerGrams directData pair0857 698 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0698
    698 pair_query0698.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0698
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0698
      14 24 11 27 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0857.permutations pair_query0698.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0698
        857 698 226 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0698
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 27 24
        12 2 26 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 11 24
        238 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0965 ordered_query0761
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 11 27 14
        238 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1619 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 11 14
        12 2 3 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0857_0752 :
    rowColumnCheck integerGrams directData pair0857 752 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0752
    752 pair_query0752.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0752
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0752
      14 24 12 26 0
      0 0 0 0
      pair_query0857.permutations pair_query0752.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0752
        857 752 226 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0752
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 26 24
        136 1 13 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 26 12 24
        106 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0964 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 26 14
        106 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1620 ordered_query1756
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 12 14
        136 1 25 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1003 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0857_0805 :
    rowColumnCheck integerGrams directData pair0857 805 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0805
    805 pair_query0805.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0805
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0805
      14 24 13 25 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0857.permutations pair_query0805.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0805
        857 805 226 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0805
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 25 24
        128 1 23 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 13 24
        98 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 25 14
        98 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 13 14
        128 1 35 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0857_0857 :
    rowColumnCheck integerGrams directData pair0857 857 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0857
    857 pair_query0857.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0857
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0857
      14 24 14 24 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0857.permutations pair_query0857.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0857
        857 857 226 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0857
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 24 24
        0 0 14 24 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0962 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 24 14 24
        226 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0962 ordered_query0962
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 14 24 14
        226 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1622 ordered_query1622
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 14 14
        0 0 24 14 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1622 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0857_0908 :
    rowColumnCheck integerGrams directData pair0857 908 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair0908
    908 pair_query0908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair0908
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair0908
      14 24 15 23 0
      0 0 0 0
      pair_query0857.permutations pair_query0908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair0908
        857 908 226 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query0908
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 23 24
        8 1 23 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0925 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 23 15 24
        234 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0961 ordered_query1029
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 15 23 14
        234 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1623 ordered_query1555
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 15 14
        8 1 15 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0633 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0857_1119 :
    rowColumnCheck integerGrams directData pair0857 1119 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair1119
    1119 pair_query1119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair1119
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair1119
      14 24 19 36 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0857.permutations pair_query1119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair1119
        857 1119 226 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query1119
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 19 36 24
        74 3 3 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0957 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 19 24
        168 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0974 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 36 14
        168 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1627 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 19 14
        74 3 14 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1644 ordered_query1287
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0857_1254 :
    rowColumnCheck integerGrams directData pair0857 1254 = true := by
  apply row_decoded_column integerGrams directData pair0857 pair1254
    1254 pair_query1254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0857 pair1254
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0857 pair1254
      14 24 22 33 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0857.permutations pair_query1254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0857 pair1254
        857 1254 226 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0857 pair_query1254
        holo_map226 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 33 24
        138 2 4 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0960 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 33 22 24
        104 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0971 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 33 14
        104 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1630 ordered_query2225
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 22 14
        138 2 22 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0858_0029 :
    rowColumnCheck integerGrams directData pair0858 29 = true := by
  apply row_decoded_column integerGrams directData pair0858 pair0029
    29 pair_query0029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0029
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0858 pair0029
      14 25 0 29 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0858.permutations pair_query0029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0858 pair0029
        858 29 98 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0858 pair_query0029
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 29 25
        200 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0938 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 0 25
        170 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0967 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 29 14
        170 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1675 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 0 14
        200 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0858_0286 :
    rowColumnCheck integerGrams directData pair0858 286 = true := by
  apply row_decoded_column integerGrams directData pair0858 pair0286
    286 pair_query0286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0858 pair0286
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0858 pair0286
      14 25 4 28 0
      0 0 0 0
      pair_query0858.permutations pair_query0286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0858 pair0286
        858 286 98 2 3 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0858 pair_query0286
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 28 25
        204 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 28 4 25
        174 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0966 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 28 14
        174 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1890
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 4 14
        204 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
