/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch006.coefficient_0743_0743
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0743_0743 :
    rowColumnCheck integerGrams directData pair0743 743 = true := by
  apply row_decoded_column integerGrams directData pair0743 pair0743
    743 pair_query0743.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0743
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0743 pair0743
      12 17 12 17 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0743.permutations pair_query0743.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0743 pair0743
        743 743 74 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0743
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 17 17
        0 0 12 17 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 17 12 17
        74 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0821 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 17 12
        74 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query1151
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 12 12
        0 0 17 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1151 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0743_0796 :
    rowColumnCheck integerGrams directData pair0743 796 = true := by
  apply row_decoded_column integerGrams directData pair0743 pair0796
    796 pair_query0796.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0796
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0743 pair0796
      12 17 13 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0743.permutations pair_query0796.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0743 pair0796
        743 796 74 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0796
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 16 17
        8 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 16 13 17
        66 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0820 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 16 12
        66 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1152 ordered_query1084
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 13 12
        8 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0743_0852 :
    rowColumnCheck integerGrams directData pair0743 852 = true := by
  apply row_decoded_column integerGrams directData pair0743 pair0852
    852 pair_query0852.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0852
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0743 pair0852
      12 17 14 19 0
      0 0 0 0
      pair_query0743.permutations pair_query0852.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0743 pair0852
        743 852 74 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0852
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 19 17
        136 1 3 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 19 14 17
        194 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0823 ordered_query0955
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 14 19 12
        194 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1153 ordered_query1285
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 14 12
        136 1 24 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0743_0903 :
    rowColumnCheck integerGrams directData pair0743 903 = true := by
  apply row_decoded_column integerGrams directData pair0743 pair0903
    903 pair_query0903.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair0903
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0743 pair0903
      12 17 15 18 0
      0 0 0 0
      pair_query0743.permutations pair_query0903.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0743 pair0903
        743 903 74 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0743 pair_query0903
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 18 17
        128 1 3 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 18 15 17
        202 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0822 ordered_query1022
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 15 18 12
        202 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1154 ordered_query1218
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 15 12
        128 1 34 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0743_1344 :
    rowColumnCheck integerGrams directData pair0743 1344 = true := by
  apply row_decoded_column integerGrams directData pair0743 pair1344
    1344 pair_query1344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair1344
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0743 pair1344
      12 17 24 36 0
      0 0 0 0
      pair_query0743.permutations pair_query1344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0743 pair1344
        743 1344 74 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0743 pair_query1344
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 24 36 17
        106 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0828 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 24 17
        32 1 6 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 36 12
        32 1 31 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 24 12
        106 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1175 ordered_query1620
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0743_1539 :
    rowColumnCheck integerGrams directData pair0743 1539 = true := by
  apply row_decoded_column integerGrams directData pair0743 pair1539
    1539 pair_query1539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0743 pair1539
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0743 pair1539
      12 17 29 31 0
      0 0 0 0
      pair_query0743.permutations pair_query1539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0743 pair1539
        743 1539 74 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0743 pair_query1539
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 31 17
        34 1 6 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 31 29 17
        104 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0835 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 31 12
        104 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1168 ordered_query2089
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 29 12
        34 1 21 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0856 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0744_0153 :
    rowColumnCheck integerGrams directData pair0744 153 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0153
    153 pair_query0153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0153
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0153
      12 18 2 22 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0744.permutations pair_query0153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0153
        744 153 202 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0153
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 22 18
        200 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 2 18
        2 1 6 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 22 12
        2 1 12 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 2 12
        200 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1228 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0744_0402 :
    rowColumnCheck integerGrams directData pair0744 402 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0402
    402 pair_query0402.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0402
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0402
      12 18 6 21 0
      0 0 0 0
      pair_query0744.permutations pair_query0402.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0402
        744 402 202 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0402
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 21 18
        204 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 21 6 18
        6 2 9 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0825 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 21 12
        6 2 12 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1212 ordered_query1419
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 6 12
        204 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1227 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0744_0635 :
    rowColumnCheck integerGrams directData pair0744 635 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0635
    635 pair_query0635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0635
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0635
      12 18 10 20 0
      0 0 0 0
      pair_query0744.permutations pair_query0635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0635
        744 635 202 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0635
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 20 18
        140 2 24 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0814 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 20 10 18
        70 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0824 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 20 12
        70 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1216 ordered_query1352
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 10 12
        140 2 2 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0744_0744 :
    rowColumnCheck integerGrams directData pair0744 744 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0744
    744 pair_query0744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0744
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0744
      12 18 12 18 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0744.permutations pair_query0744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0744
        744 744 202 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0744
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 18 18
        0 0 12 18 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 18 12 18
        202 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0822 ordered_query0822
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 12 18 12
        202 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1218 ordered_query1218
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 12 12
        0 0 18 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1218 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0744_0799 :
    rowColumnCheck integerGrams directData pair0744 799 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0799
    799 pair_query0799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0799
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0799
      12 18 13 19 0
      0 0 0 0
      pair_query0744.permutations pair_query0799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0799
        744 799 202 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0799
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 19 18
        8 1 3 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 19 13 18
        194 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0823 ordered_query0889
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 13 19 12
        194 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1219 ordered_query1285
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 13 12
        8 1 24 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0744_0849 :
    rowColumnCheck integerGrams directData pair0744 849 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0849
    849 pair_query0849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0849
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0849
      12 18 14 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0744.permutations pair_query0849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0849
        744 849 202 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0849
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 16 18
        136 1 3 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 16 14 18
        66 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0820 ordered_query0956
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 14 16 12
        66 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1220 ordered_query1084
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 14 12
        136 1 14 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0573 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0744_0902 :
    rowColumnCheck integerGrams directData pair0744 902 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair0902
    902 pair_query0902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair0902
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair0902
      12 18 15 17 0
      0 0 0 0
      pair_query0744.permutations pair_query0902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair0902
        744 902 202 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query0902
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 17 18
        128 1 3 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 17 15 18
        74 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0821 ordered_query1023
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 15 17 12
        74 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1221 ordered_query1151
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 15 12
        128 1 24 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0973 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0744_1386 :
    rowColumnCheck integerGrams directData pair0744 1386 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair1386
    1386 pair_query1386.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair1386
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair1386
      12 18 25 36 0
      0 0 0 0
      pair_query0744.permutations pair_query1386.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair1386
        744 1386 202 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query1386
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 25 36 18
        234 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0829 ordered_query2430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 25 18
        32 1 6 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 36 12
        32 1 32 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1231 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 36 25 12
        234 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1242 ordered_query1687
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0744_1540 :
    rowColumnCheck integerGrams directData pair0744 1540 = true := by
  apply row_decoded_column integerGrams directData pair0744 pair1540
    1540 pair_query1540.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0744 pair1540
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0744 pair1540
      12 18 29 32 0
      0 0 0 0
      pair_query0744.permutations pair_query1540.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0744 pair1540
        744 1540 202 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0744 pair_query1540
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 32 18
        34 1 6 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 32 29 18
        232 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0836 ordered_query1961
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 29 32 12
        232 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1235 ordered_query2156
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 29 12
        34 1 22 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1238 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0896 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0745_0217 :
    rowColumnCheck integerGrams directData pair0745 217 = true := by
  apply row_decoded_column integerGrams directData pair0745 pair0217
    217 pair_query0217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0217
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0745 pair0217
      12 19 3 22 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0745.permutations pair_query0217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0745 pair0217
        745 217 194 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0217
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 22 19
        192 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0807 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 3 19
        2 1 6 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 22 12
        2 1 13 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 3 12
        192 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0745_0462 :
    rowColumnCheck integerGrams directData pair0745 462 = true := by
  apply row_decoded_column integerGrams directData pair0745 pair0462
    462 pair_query0462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0462
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0745 pair0462
      12 19 7 21 0
      0 0 0 0
      pair_query0745.permutations pair_query0462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0745 pair0462
        745 462 194 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0462
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 21 19
        196 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 21 7 19
        6 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0825 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 21 12
        6 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query1419
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 7 12
        196 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0745_0691 :
    rowColumnCheck integerGrams directData pair0745 691 = true := by
  apply row_decoded_column integerGrams directData pair0745 pair0691
    691 pair_query0691.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0691
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0745 pair0691
      12 19 11 20 0
      0 0 0 0
      pair_query0745.permutations pair_query0691.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0745 pair0691
        745 691 194 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0691
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 20 19
        132 2 24 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0815 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 20 11 19
        70 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0824 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 20 12
        70 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query1352
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 11 12
        132 2 2 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0745_0745 :
    rowColumnCheck integerGrams directData pair0745 745 = true := by
  apply row_decoded_column integerGrams directData pair0745 pair0745
    745 pair_query0745.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0745
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0745 pair0745
      12 19 12 19 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0745.permutations pair_query0745.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0745 pair0745
        745 745 194 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0745
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 19 19
        0 0 12 19 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 19 12 19
        194 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0823 ordered_query0823
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 12 19 12
        194 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1285 ordered_query1285
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 12 12
        0 0 19 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1285 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0745_0798 :
    rowColumnCheck integerGrams directData pair0745 798 = true := by
  apply row_decoded_column integerGrams directData pair0745 pair0798
    798 pair_query0798.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0745 pair0798
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0745 pair0798
      12 19 13 18 0
      0 0 0 0
      pair_query0745.permutations pair_query0798.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0745 pair0798
        745 798 194 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0745 pair_query0798
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 18 19
        8 1 3 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 18 13 19
        202 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0822 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 18 12
        202 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1286 ordered_query1218
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 13 12
        8 1 34 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1373 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
