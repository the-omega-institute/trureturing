/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch016
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch016.coefficient_1074_1264
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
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

theorem coefficient_1074_1264 :
    rowColumnCheck integerGrams directData pair1074 1264 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1264
    1264 pair_query1264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1264
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1264
      18 39 22 43 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1074.permutations pair_query1264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1264
        1074 1264 3 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1264
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 43 39
        200 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1228 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 43 22 39
        203 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1249 ordered_query1513
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 22 43 18
        203 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2635 ordered_query2899
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 22 18
        200 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2656 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1074_1311 :
    rowColumnCheck integerGrams directData pair1074 1311 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1311
    1311 pair_query1311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1311
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1311
      18 39 23 46 0
      0 0 0 0
      pair_query1074.permutations pair_query1311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1311
        1074 1311 3 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1311
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 23 46 39
        168 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1229 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 46 23 39
        171 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1252 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 46 18
        171 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2636 ordered_query3100
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 23 18
        168 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query1559
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1074_1590 :
    rowColumnCheck integerGrams directData pair1074 1590 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1590
    1590 pair_query1590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1590
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1590
      18 39 30 45 0
      0 0 0 0
      pair_query1074.permutations pair_query1590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1590
        1074 1590 3 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1590
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 30 45 39
        170 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1236 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 30 39
        169 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1251 ordered_query2049
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 30 45 18
        169 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2643 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 30 18
        170 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2658 ordered_query2028
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1074_2085 :
    rowColumnCheck integerGrams directData pair1074 2085 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair2085
    2085 pair_query2085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair2085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair2085
      18 39 47 64 0
      0 0 0 0
      pair_query1074.permutations pair_query2085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair2085
        1074 2085 3 2 3 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query2085
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 47 64 39
        155 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1253 ordered_query4327
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 47 39
        152 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1270 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 64 18
        152 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 64 47 18
        155 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2677 ordered_query3167
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1074_2190 :
    rowColumnCheck integerGrams directData pair1074 2190 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair2190
    2190 pair_query2190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair2190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair2190
      18 39 54 57 0
      0 0 0 0
      pair_query1074.permutations pair_query2190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair2190
        1074 2190 3 2 3 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query2190
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 57 39
        153 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 57 54 39
        154 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1263 ordered_query3657
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 54 57 18
        154 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2667 ordered_query3837
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 54 18
        153 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1074_2211 :
    rowColumnCheck integerGrams directData pair1074 2211 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair2211
    2211 pair_query2211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair2211
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair2211
      18 39 55 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1074.permutations pair_query2211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair2211
        1074 2211 3 2 3 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query2211
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 55 66 39
        185 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1261 ordered_query4461
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 66 55 39
        186 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1272 ordered_query3724
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 55 66 18
        186 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2668 ordered_query4440
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 66 55 18
        185 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2679 ordered_query3703
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1074_2221 :
    rowColumnCheck integerGrams directData pair1074 2221 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair2221
    2221 pair_query2221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair2221
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair2221
      18 39 56 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1074.permutations pair_query2221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair2221
        1074 2221 3 2 3 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query2221
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 56 65 39
        187 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1262 ordered_query4394
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 65 56 39
        184 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1271 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 65 18
        184 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2669 ordered_query4373
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 65 56 18
        187 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2678 ordered_query3770
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1075_0110 :
    rowColumnCheck integerGrams directData pair1075 110 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair0110
    110 pair_query0110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair0110
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair0110
      18 40 1 44 0
      0 0 0 0
      pair_query1075.permutations pair_query0110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair0110
        1075 110 11 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query0110
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 44 40
        130 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 1 40
        137 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1250 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 44 18
        137 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 1 18
        130 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2724 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1075_0974 :
    rowColumnCheck integerGrams directData pair1075 974 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair0974
    974 pair_query0974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair0974
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair0974
      18 40 16 38 0
      0 0 0 0
      pair_query1075.permutations pair_query0974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair0974
        1075 974 11 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query0974
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 38 40
        136 1 14 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 38 16 40
        131 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1244 ordered_query1112
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 16 38 18
        131 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2696 ordered_query2564
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 16 18
        136 1 37 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1484 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1075_1023 :
    rowColumnCheck integerGrams directData pair1075 1023 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair1023
    1023 pair_query1023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair1023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair1023
      18 40 17 37 0
      0 0 0 0
      pair_query1075.permutations pair_query1023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair1023
        1075 1023 11 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query1023
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 37 40
        128 1 24 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 17 40
        139 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1243 ordered_query1179
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 17 37 18
        139 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2697 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 17 18
        128 1 17 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1075_1075 :
    rowColumnCheck integerGrams directData pair1075 1075 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair1075
    1075 pair_query1075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair1075
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair1075
      18 40 18 40 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1075.permutations pair_query1075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair1075
        1075 1075 11 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query1075
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 40 40
        0 0 18 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 40 18 40
        11 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1246 ordered_query1246
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 18 40 18
        11 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2698 ordered_query2698
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 18 18
        0 0 40 18 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2698 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1075_1122 :
    rowColumnCheck integerGrams directData pair1075 1122 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair1122
    1122 pair_query1122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair1122
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair1122
      18 40 19 39 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1075.permutations pair_query1122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair1122
        1075 1122 11 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query1122
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 39 40
        8 1 24 27 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 19 40
        3 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1245 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 39 18
        3 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2699 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 19 18
        8 1 37 34 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2719 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1075_1354 :
    rowColumnCheck integerGrams directData pair1075 1354 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair1354
    1354 pair_query1354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair1354
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair1354
      18 40 24 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1075.permutations pair_query1354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair1354
        1075 1354 11 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query1354
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 24 46 40
        160 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1230 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 46 24 40
        171 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1252 ordered_query1648
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 24 46 18
        171 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2704 ordered_query3100
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 24 18
        160 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2726 ordered_query1626
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1075_1626 :
    rowColumnCheck integerGrams directData pair1075 1626 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair1626
    1626 pair_query1626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair1626
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair1626
      18 40 31 45 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1075.permutations pair_query1626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair1626
        1075 1626 11 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query1626
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 31 45 40
        162 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1237 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 31 40
        169 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1251 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 45 18
        169 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2711 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 31 18
        162 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2725 ordered_query2095
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1075_2104 :
    rowColumnCheck integerGrams directData pair1075 2104 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair2104
    2104 pair_query2104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair2104
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair2104
      18 40 48 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1075.permutations pair_query2104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair2104
        1075 2104 11 3 3 7 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query2104
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 48 64 40
        147 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1254 ordered_query4328
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 48 40
        152 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1270 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 64 18
        152 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 64 48 18
        147 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2744 ordered_query3234
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1075_2191 :
    rowColumnCheck integerGrams directData pair1075 2191 = true := by
  apply row_decoded_column integerGrams directData pair1075 pair2191
    2191 pair_query2191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1075 pair2191
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1075 pair2191
      18 40 54 58 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1075.permutations pair_query2191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1075 pair2191
        1075 2191 11 3 3 8 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1075 pair_query2191
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 58 40
        153 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 58 54 40
        146 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1264 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 58 18
        146 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query3904
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 54 18
        153 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1076_0425 :
    rowColumnCheck integerGrams directData pair1076 425 = true := by
  apply row_decoded_column integerGrams directData pair1076 pair0425
    425 pair_query0425.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1076 pair0425
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1076 pair0425
      18 41 6 44 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1076.permutations pair_query0425.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1076 pair0425
        1076 425 143 4 1 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1076 pair_query0425
        holo_map143 holo_dim4 holo_nums4
        entry_holo4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 44 41
        6 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1212 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 6 41
        137 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1250 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 44 18
        137 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2753 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 6 18
        6 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2791 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1076_1076 :
    rowColumnCheck integerGrams directData pair1076 1076 = true := by
  apply row_decoded_column integerGrams directData pair1076 pair1076
    1076 pair_query1076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1076 pair1076
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1076 pair1076
      18 41 18 41 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1076.permutations pair_query1076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1076 pair1076
        1076 1076 143 4 1 1 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1076 pair_query1076
        holo_map143 holo_dim4 holo_nums4
        entry_holo4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 41 41
        0 0 18 41 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 41 18 41
        143 4 1 1 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1247 ordered_query1247
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 18 41 18
        143 4 4 4 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2765 ordered_query2765
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 18 18
        0 0 41 18 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2765 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1076_1169 :
    rowColumnCheck integerGrams directData pair1076 1169 = true := by
  apply row_decoded_column integerGrams directData pair1076 pair1169
    1169 pair_query1169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1076 pair1169
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1076 pair1169
      18 41 20 39 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1076.permutations pair_query1169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1076 pair1169
        1076 1169 143 4 1 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1076 pair_query1169
        holo_map143 holo_dim4 holo_nums4
        entry_holo4_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 39 41
        140 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query2654
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 20 41
        3 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1245 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 39 18
        3 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 39 20 18
        140 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2786 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
