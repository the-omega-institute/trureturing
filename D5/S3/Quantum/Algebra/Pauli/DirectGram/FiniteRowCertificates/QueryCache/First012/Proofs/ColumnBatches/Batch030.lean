/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch030
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch030.coefficient_0780_1801
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0780_1801 :
    rowColumnCheck integerGrams directData pair0780 1801 = true := by
  apply row_decoded_column integerGrams directData pair0780 pair1801
    1801 pair_query1801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1801
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0780 pair1801
      12 54 36 55 0
      0 0 0 0
      pair_query0780.permutations pair_query1801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0780 pair1801
        780 1801 83 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1801
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 55 54
        32 1 6 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 55 36 54
        115 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0859 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 55 12
        115 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query3697
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 36 12
        32 1 38 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0780_1999 :
    rowColumnCheck integerGrams directData pair0780 1999 = true := by
  apply row_decoded_column integerGrams directData pair0780 pair1999
    1999 pair_query1999.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1999
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0780 pair1999
      12 54 43 64 0
      0 0 0 0
      pair_query0780.permutations pair_query1999.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0780 pair1999
        780 1999 83 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1999
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 64 54
        1 1 6 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 64 43 54
        82 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0868 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 64 12
        82 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query4300
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 43 12
        1 1 27 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1096 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0780_2021 :
    rowColumnCheck integerGrams directData pair0780 2021 = true := by
  apply row_decoded_column integerGrams directData pair0780 pair2021
    2021 pair_query2021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair2021
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0780 pair2021
      12 54 44 63 0
      0 0 0 0
      pair_query0780.permutations pair_query2021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0780 pair2021
        780 2021 83 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0780 pair_query2021
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 44 63 54
        67 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0848 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 44 54
        16 1 6 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 63 12
        16 1 27 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 44 12
        67 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query2960
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0781_0781 :
    rowColumnCheck integerGrams directData pair0781 781 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair0781
    781 pair_query0781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair0781
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair0781
      12 55 12 55 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0781.permutations pair_query0781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair0781
        781 781 115 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query0781
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 55 55
        0 0 12 55 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0859 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 55 12 55
        115 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0859 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 55 12
        115 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query3697
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 12 12
        0 0 55 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3697 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0781_1277 :
    rowColumnCheck integerGrams directData pair0781 1277 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair1277
    1277 pair_query1277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1277
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair1277
      12 55 22 56 0
      0 0 0 0
      pair_query0781.permutations pair_query1277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair1277
        781 1277 115 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1277
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 56 55
        2 1 6 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 56 22 55
        113 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0860 ordered_query1529
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 22 56 12
        113 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3707 ordered_query3764
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 22 12
        2 1 28 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0781_1318 :
    rowColumnCheck integerGrams directData pair0781 1318 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair1318
    1318 pair_query1318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1318
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair1318
      12 55 23 53 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0781.permutations pair_query1318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair1318
        781 1318 115 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1318
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 23 53 55
        98 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0827 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 23 55
        17 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 53 12
        17 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 23 12
        98 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3738 ordered_query1553
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0781_1483 :
    rowColumnCheck integerGrams directData pair0781 1483 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair1483
    1483 pair_query1483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1483
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair1483
      12 55 27 52 0
      0 0 0 0
      pair_query0781.permutations pair_query1483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair1483
        781 1483 115 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1483
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 27 52 55
        102 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0831 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 27 55
        21 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0856 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 52 12
        21 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 27 12
        102 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3737 ordered_query1821
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0781_1521 :
    rowColumnCheck integerGrams directData pair0781 1521 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair1521
    1521 pair_query1521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair1521
      12 55 28 51 0
      0 0 0 0
      pair_query0781.permutations pair_query1521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair1521
        781 1521 115 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1521
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 51 55
        38 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0832 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 51 28 55
        85 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0855 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 51 12
        85 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query3429
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 28 12
        38 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0781_1555 :
    rowColumnCheck integerGrams directData pair0781 1555 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair1555
    1555 pair_query1555.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1555
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair1555
      12 55 29 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0781.permutations pair_query1555.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair1555
        781 1555 115 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1555
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 47 55
        34 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 47 29 55
        81 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0851 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 47 12
        81 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query3161
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 29 12
        34 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0781_1800 :
    rowColumnCheck integerGrams directData pair0781 1800 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair1800
    1800 pair_query1800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1800
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair1800
      12 55 36 54 0
      0 0 0 0
      pair_query0781.permutations pair_query1800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair1800
        781 1800 115 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1800
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 54 55
        32 1 6 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 54 36 55
        83 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0858 ordered_query2467
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 36 54 12
        83 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3721 ordered_query3630
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 36 12
        32 1 28 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0781_2000 :
    rowColumnCheck integerGrams directData pair0781 2000 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair2000
    2000 pair_query2000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair2000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair2000
      12 55 43 65 0
      0 0 0 0
      pair_query0781.permutations pair_query2000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair2000
        781 2000 115 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query2000
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 65 55
        1 1 6 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 65 43 55
        114 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0869 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 65 12
        114 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3728 ordered_query4367
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 43 12
        1 1 28 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0781_2043 :
    rowColumnCheck integerGrams directData pair0781 2043 = true := by
  apply row_decoded_column integerGrams directData pair0781 pair2043
    2043 pair_query2043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair2043
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0781 pair2043
      12 55 45 63 0
      0 0 0 0
      pair_query0781.permutations pair_query2043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0781 pair2043
        781 2043 115 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0781 pair_query2043
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 45 63 55
        99 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0849 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 45 55
        16 1 6 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 63 12
        16 1 28 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 45 12
        99 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3748 ordered_query3027
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0782_0782 :
    rowColumnCheck integerGrams directData pair0782 782 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair0782
    782 pair_query0782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair0782
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair0782
      12 56 12 56 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0782.permutations pair_query0782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair0782
        782 782 113 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query0782
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 56 56
        0 0 12 56 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 56 12 56
        113 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0860 ordered_query0860
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 12 56 12
        113 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3764 ordered_query3764
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 12 12
        0 0 56 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3764 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0782_1276 :
    rowColumnCheck integerGrams directData pair0782 1276 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair1276
    1276 pair_query1276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair1276
      12 56 22 55 0
      0 0 0 0
      pair_query0782.permutations pair_query1276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair1276
        782 1276 113 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1276
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 55 56
        2 1 6 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 55 22 56
        115 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0859 ordered_query1530
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 22 55 12
        115 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3774 ordered_query3697
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 22 12
        2 1 38 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0782_1562 :
    rowColumnCheck integerGrams directData pair0782 1562 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair1562
    1562 pair_query1562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1562
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair1562
      12 56 29 54 0
      0 0 0 0
      pair_query0782.permutations pair_query1562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair1562
        782 1562 113 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1562
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 54 56
        34 1 6 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 54 29 56
        83 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0858 ordered_query1999
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 29 54 12
        83 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3781 ordered_query3630
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 29 12
        34 1 38 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0782_1598 :
    rowColumnCheck integerGrams directData pair0782 1598 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair1598
    1598 pair_query1598.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1598
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair1598
      12 56 30 53 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0782.permutations pair_query1598.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair1598
        782 1598 113 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1598
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 53 56
        96 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0834 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 30 56
        17 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 53 12
        17 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 30 12
        96 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0782_1735 :
    rowColumnCheck integerGrams directData pair0782 1735 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair1735
    1735 pair_query1735.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1735
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair1735
      12 56 34 52 0
      0 0 0 0
      pair_query0782.permutations pair_query1735.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair1735
        782 1735 113 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1735
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 34 52 56
        100 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0838 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 34 56
        21 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0856 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 52 12
        21 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 34 12
        100 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query2290
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0782_1766 :
    rowColumnCheck integerGrams directData pair0782 1766 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair1766
    1766 pair_query1766.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1766
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair1766
      12 56 35 51 0
      0 0 0 0
      pair_query0782.permutations pair_query1766.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair1766
        782 1766 113 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1766
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 35 51 56
        36 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0839 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 51 35 56
        85 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0855 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 51 12
        85 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3787 ordered_query3429
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 35 12
        36 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query2357
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0782_1793 :
    rowColumnCheck integerGrams directData pair0782 1793 = true := by
  apply row_decoded_column integerGrams directData pair0782 pair1793
    1793 pair_query1793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1793
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0782 pair1793
      12 56 36 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0782.permutations pair_query1793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0782 pair1793
        782 1793 113 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1793
        holo_map113 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 47 56
        32 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 47 36 56
        81 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0851 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 47 12
        81 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3788 ordered_query3161
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 36 12
        32 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
