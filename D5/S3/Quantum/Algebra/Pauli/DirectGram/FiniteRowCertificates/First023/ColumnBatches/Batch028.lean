/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch028
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch028.coefficient_1326_1488
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1326_1488 :
    rowColumnCheck integerGrams directData pair1326 1488 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1488
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1488
      23 61 27 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1326.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1488
        1326 1488 54 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 57 61
        4 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 27 61
        50 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 57 23
        50 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 27 23
        4 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1326_1533 :
    rowColumnCheck integerGrams directData pair1326 1533 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1533
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1533
      23 61 28 63 0
      0 0 0 0
      pair_query1326.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1533
        1326 1533 54 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 63 61
        68 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 28 61
        114 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 63 23
        114 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4115 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 28 23
        68 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1570 :
    rowColumnCheck integerGrams directData pair1326 1570 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1570
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1570
      23 61 29 62 0
      0 0 0 0
      pair_query1326.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1570
        1326 1570 54 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 62 61
        64 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 29 61
        118 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 62 23
        118 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 29 23
        64 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1747 :
    rowColumnCheck integerGrams directData pair1326 1747 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1747
    1747 pair_query1747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1747
      23 61 34 64 0
      0 0 0 0
      pair_query1326.permutations pair_query1747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1747
        1326 1747 54 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1747
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 64 61
        6 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 34 61
        48 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 64 23
        48 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 34 23
        6 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_1941 :
    rowColumnCheck integerGrams directData pair1326 1941 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair1941
    1941 pair_query1941.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair1941
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair1941
      23 61 41 55 0
      0 0 0 0
      pair_query1326.permutations pair_query1941.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair1941
        1326 1941 54 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query1941
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 55 61
        39 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 41 61
        17 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 55 23
        17 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 41 23
        39 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1326_2031 :
    rowColumnCheck integerGrams directData pair1326 2031 = true := by
  apply row_decoded_column integerGrams directData pair1326 pair2031
    2031 pair_query2031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1326 pair2031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1326 pair2031
      23 61 45 51 0
      0 0 0 0
      pair_query1326.permutations pair_query2031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1326 pair2031
        1326 2031 54 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1326 pair_query2031
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 51 61
        1 1 8 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 45 61
        55 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 51 23
        55 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 45 23
        1 1 34 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_0565 :
    rowColumnCheck integerGrams directData pair1327 565 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair0565
    565 pair_query0565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair0565
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair0565
      23 62 8 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1327.permutations pair_query0565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair0565
        1327 565 118 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query0565
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 65 62
        102 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 8 62
        16 1 8 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 65 23
        16 1 15 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 8 23
        102 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1327_1242 :
    rowColumnCheck integerGrams directData pair1327 1242 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1242
    1242 pair_query1242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1242
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1242
      23 62 21 66 0
      0 0 0 0
      pair_query1327.permutations pair_query1242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1242
        1327 1242 118 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1242
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 66 62
        100 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 21 62
        18 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 66 23
        18 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 21 23
        100 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1327 :
    rowColumnCheck integerGrams directData pair1327 1327 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1327
    1327 pair_query1327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1327
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1327
      23 62 23 62 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1327.permutations pair_query1327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1327
        1327 1327 118 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1327
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 62 62
        0 0 23 62 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 23 62
        118 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 62 23
        118 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 23 23
        0 0 62 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4177 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1327_1494 :
    rowColumnCheck integerGrams directData pair1327 1494 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1494
    1494 pair_query1494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1494
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1494
      23 62 27 63 0
      0 0 0 0
      pair_query1327.permutations pair_query1494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1494
        1327 1494 118 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1494
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 63 62
        4 1 5 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 27 62
        114 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 63 23
        114 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 27 23
        4 1 29 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1527 :
    rowColumnCheck integerGrams directData pair1327 1527 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1527
    1527 pair_query1527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1527
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1527
      23 62 28 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1327.permutations pair_query1527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1527
        1327 1527 118 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1527
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 57 62
        68 1 5 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 28 62
        50 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 57 23
        50 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 28 23
        68 1 19 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0775 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1327_1569 :
    rowColumnCheck integerGrams directData pair1327 1569 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1569
    1569 pair_query1569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1569
      23 62 29 61 0
      0 0 0 0
      pair_query1327.permutations pair_query1569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1569
        1327 1569 118 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1569
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 61 62
        64 1 5 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 29 62
        54 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 61 23
        54 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 29 23
        64 1 29 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1175 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1779 :
    rowColumnCheck integerGrams directData pair1327 1779 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1779
    1779 pair_query1779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1779
      23 62 35 64 0
      0 0 0 0
      pair_query1327.permutations pair_query1779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1779
        1327 1779 118 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1779
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 64 62
        70 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 35 62
        48 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 64 23
        48 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 35 23
        70 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_1966 :
    rowColumnCheck integerGrams directData pair1327 1966 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair1966
    1966 pair_query1966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair1966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair1966
      23 62 42 55 0
      0 0 0 0
      pair_query1327.permutations pair_query1966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair1966
        1327 1966 118 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query1966
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 55 62
        103 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 42 62
        17 1 8 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 55 23
        17 1 35 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 42 23
        103 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1327_2032 :
    rowColumnCheck integerGrams directData pair1327 2032 = true := by
  apply row_decoded_column integerGrams directData pair1327 pair2032
    2032 pair_query2032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1327 pair2032
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1327 pair2032
      23 62 45 52 0
      0 0 0 0
      pair_query1327.permutations pair_query2032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1327 pair2032
        1327 2032 118 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1327 pair_query2032
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 52 62
        1 1 8 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 45 62
        119 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 52 23
        119 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 45 23
        1 1 35 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_0791 :
    rowColumnCheck integerGrams directData pair1328 791 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair0791
    791 pair_query0791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair0791
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair0791
      23 63 12 65 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1328.permutations pair_query0791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair0791
        1328 791 114 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query0791
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 65 63
        98 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 12 63
        16 1 8 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 65 23
        16 1 16 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 12 23
        98 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1328_1287 :
    rowColumnCheck integerGrams directData pair1328 1287 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1287
    1287 pair_query1287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1287
      23 63 22 66 0
      0 0 0 0
      pair_query1328.permutations pair_query1287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1287
        1328 1287 114 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1287
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 66 63
        96 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 22 63
        18 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 66 23
        18 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 22 23
        96 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4287 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1328 :
    rowColumnCheck integerGrams directData pair1328 1328 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1328
    1328 pair_query1328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1328
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1328
      23 63 23 63 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1328.permutations pair_query1328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1328
        1328 1328 114 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1328
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 63 63
        0 0 23 63 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 23 63
        114 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 63 23
        114 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4244 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 23 23
        0 0 63 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4244 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1328_1493 :
    rowColumnCheck integerGrams directData pair1328 1493 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1493
    1493 pair_query1493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1493
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1493
      23 63 27 62 0
      0 0 0 0
      pair_query1328.permutations pair_query1493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1493
        1328 1493 114 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1493
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 62 63
        4 1 5 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 27 63
        118 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 62 23
        118 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 27 23
        4 1 39 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1328_1531 :
    rowColumnCheck integerGrams directData pair1328 1531 = true := by
  apply row_decoded_column integerGrams directData pair1328 pair1531
    1531 pair_query1531.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1328 pair1531
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1328 pair1531
      23 63 28 61 0
      0 0 0 0
      pair_query1328.permutations pair_query1531.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1328 pair1531
        1328 1531 114 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1328 pair_query1531
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 61 63
        68 1 5 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 28 63
        54 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 61 23
        54 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4249 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 28 23
        68 1 39 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1575 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
