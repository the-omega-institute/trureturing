/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch024
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch024.coefficient_0770_2184
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0770_2184 :
    rowColumnCheck integerGrams directData pair0770 2184 = true := by
  apply row_decoded_column integerGrams directData pair0770 pair2184
    2184 pair_query2184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair2184
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0770 pair2184
      12 44 53 64 0
      0 0 0 0
      pair_query0770.permutations pair_query2184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0770 pair2184
        770 2184 67 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0770 pair_query2184
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 64 44
        17 1 6 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 64 53 44
        82 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0868 ordered_query3595
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 53 64 12
        82 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3001 ordered_query4300
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 53 12
        17 1 27 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1096 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0770_2196 :
    rowColumnCheck integerGrams directData pair0770 2196 = true := by
  apply row_decoded_column integerGrams directData pair0770 pair2196
    2196 pair_query2196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair2196
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0770 pair2196
      12 44 54 63 0
      0 0 0 0
      pair_query0770.permutations pair_query2196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0770 pair2196
        770 2196 67 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0770 pair_query2196
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 54 63 44
        83 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0858 ordered_query4265
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 54 44
        16 1 6 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 63 12
        16 1 37 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 63 54 12
        83 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3011 ordered_query3630
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0771_0771 :
    rowColumnCheck integerGrams directData pair0771 771 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair0771
    771 pair_query0771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair0771
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair0771
      12 45 12 45 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0771.permutations pair_query0771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair0771
        771 771 99 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query0771
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 45 45
        0 0 12 45 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0849 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 45 12 45
        99 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0849 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 45 12
        99 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query3027
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 12 12
        0 0 45 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3027 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0771_1267 :
    rowColumnCheck integerGrams directData pair0771 1267 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair1267
    1267 pair_query1267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair1267
      12 45 22 46 0
      0 0 0 0
      pair_query0771.permutations pair_query1267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair1267
        771 1267 99 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1267
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 46 45
        2 1 6 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 46 22 45
        97 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0850 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 46 12
        97 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3037 ordered_query3094
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 22 12
        2 1 27 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1096 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0771_1308 :
    rowColumnCheck integerGrams directData pair0771 1308 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair1308
    1308 pair_query1308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1308
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair1308
      12 45 23 43 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0771.permutations pair_query1308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair1308
        771 1308 99 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1308
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 23 43 45
        98 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0827 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 23 45
        1 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 43 12
        1 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 23 12
        98 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query1553
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0771_1473 :
    rowColumnCheck integerGrams directData pair0771 1473 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair1473
    1473 pair_query1473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1473
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair1473
      12 45 27 42 0
      0 0 0 0
      pair_query0771.permutations pair_query1473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair1473
        771 1473 99 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1473
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 27 42 45
        102 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0831 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 27 45
        5 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 42 12
        5 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 27 12
        102 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query1821
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0771_1511 :
    rowColumnCheck integerGrams directData pair0771 1511 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair1511
    1511 pair_query1511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair1511
      12 45 28 41 0
      0 0 0 0
      pair_query0771.permutations pair_query1511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair1511
        771 1511 99 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1511
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 41 45
        38 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0832 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 28 45
        69 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 41 12
        69 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 28 12
        38 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0771_1545 :
    rowColumnCheck integerGrams directData pair0771 1545 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair1545
    1545 pair_query1545.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1545
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair1545
      12 45 29 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0771.permutations pair_query1545.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair1545
        771 1545 99 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1545
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 37 45
        34 1 6 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 37 29 45
        65 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0841 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 37 12
        65 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query2491
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 29 12
        34 1 17 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0696 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0771_1790 :
    rowColumnCheck integerGrams directData pair0771 1790 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair1790
    1790 pair_query1790.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1790
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair1790
      12 45 36 44 0
      0 0 0 0
      pair_query0771.permutations pair_query1790.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair1790
        771 1790 99 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1790
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 44 45
        32 1 6 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 44 36 45
        67 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0848 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 44 12
        67 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query2960
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 36 12
        32 1 27 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1096 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0771_2185 :
    rowColumnCheck integerGrams directData pair0771 2185 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair2185
    2185 pair_query2185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair2185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair2185
      12 45 53 65 0
      0 0 0 0
      pair_query0771.permutations pair_query2185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair2185
        771 2185 99 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query2185
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 65 45
        17 1 6 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 65 53 45
        114 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0869 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 65 12
        114 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query4367
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 53 12
        17 1 28 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0771_2208 :
    rowColumnCheck integerGrams directData pair0771 2208 = true := by
  apply row_decoded_column integerGrams directData pair0771 pair2208
    2208 pair_query2208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair2208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0771 pair2208
      12 45 55 63 0
      0 0 0 0
      pair_query0771.permutations pair_query2208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0771 pair2208
        771 2208 99 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0771 pair_query2208
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 55 63 45
        115 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0859 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 55 45
        16 1 6 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 63 12
        16 1 38 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 55 12
        115 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query3697
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0772_0772 :
    rowColumnCheck integerGrams directData pair0772 772 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair0772
    772 pair_query0772.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair0772
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair0772
      12 46 12 46 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0772.permutations pair_query0772.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair0772
        772 772 97 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query0772
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 46 46
        0 0 12 46 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0850 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 46 12 46
        97 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0850 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 46 12
        97 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query3094
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 12 12
        0 0 46 12 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3094 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0772_1266 :
    rowColumnCheck integerGrams directData pair0772 1266 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair1266
    1266 pair_query1266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1266
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair1266
      12 46 22 45 0
      0 0 0 0
      pair_query0772.permutations pair_query1266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair1266
        772 1266 97 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1266
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 45 46
        2 1 6 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 45 22 46
        99 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0849 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 45 12
        99 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3104 ordered_query3027
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 22 12
        2 1 37 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0772_1552 :
    rowColumnCheck integerGrams directData pair0772 1552 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair1552
    1552 pair_query1552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair1552
      12 46 29 44 0
      0 0 0 0
      pair_query0772.permutations pair_query1552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair1552
        772 1552 97 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1552
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 44 46
        34 1 6 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 44 29 46
        67 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0848 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 44 12
        67 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query2960
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 29 12
        34 1 37 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0772_1588 :
    rowColumnCheck integerGrams directData pair0772 1588 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair1588
    1588 pair_query1588.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1588
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair1588
      12 46 30 43 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0772.permutations pair_query1588.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair1588
        772 1588 97 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1588
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 43 46
        96 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0834 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 30 46
        1 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 43 12
        1 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 30 12
        96 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0772_1725 :
    rowColumnCheck integerGrams directData pair0772 1725 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair1725
    1725 pair_query1725.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1725
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair1725
      12 46 34 42 0
      0 0 0 0
      pair_query0772.permutations pair_query1725.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair1725
        772 1725 97 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1725
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 34 42 46
        100 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0838 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 34 46
        5 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 42 12
        5 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 34 12
        100 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query2290
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0772_1756 :
    rowColumnCheck integerGrams directData pair0772 1756 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair1756
    1756 pair_query1756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1756
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair1756
      12 46 35 41 0
      0 0 0 0
      pair_query0772.permutations pair_query1756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair1756
        772 1756 97 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1756
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 35 41 46
        36 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0839 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 35 46
        69 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 41 12
        69 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3117 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 35 12
        36 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query2357
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0772_1783 :
    rowColumnCheck integerGrams directData pair0772 1783 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair1783
    1783 pair_query1783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1783
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair1783
      12 46 36 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0772.permutations pair_query1783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair1783
        772 1783 97 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1783
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 37 46
        32 1 6 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 37 36 46
        65 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0841 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 37 12
        65 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query2491
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 36 12
        32 1 17 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3119 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0696 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0772_2186 :
    rowColumnCheck integerGrams directData pair0772 2186 = true := by
  apply row_decoded_column integerGrams directData pair0772 pair2186
    2186 pair_query2186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair2186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0772 pair2186
      12 46 53 66 0
      0 0 0 0
      pair_query0772.permutations pair_query2186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0772 pair2186
        772 2186 97 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0772 pair_query2186
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 66 46
        17 1 6 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 66 53 46
        112 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0870 ordered_query3597
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 53 66 12
        112 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3135 ordered_query4434
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 53 12
        17 1 29 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1176 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
