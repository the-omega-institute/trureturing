/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch019
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch019.coefficient_1600_2046
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1600_2046 :
    rowColumnCheck integerGrams directData pair1600 2046 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair2046
    2046 pair_query2046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair2046
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair2046
      30 55 45 66 0
      0 0 0 0
      pair_query1600.permutations pair_query2046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair2046
        1600 2046 19 2 9 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query2046
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 66 55
        3 2 9 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 45 55
        16 1 9 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 66 30
        16 1 28 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 45 30
        3 2 22 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3751 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_2066 :
    rowColumnCheck integerGrams directData pair1600 2066 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair2066
    2066 pair_query2066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair2066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair2066
      30 55 46 65 0
      0 0 0 0
      pair_query1600.permutations pair_query2066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair2066
        1600 2066 19 2 9 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query2066
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 65 55
        1 1 9 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 46 55
        18 2 9 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 65 30
        18 2 22 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 46 30
        1 1 28 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_0047 :
    rowColumnCheck integerGrams directData pair1601 47 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0047
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0047
      30 56 0 47 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1601.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0047
        1601 47 17 1 9 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 47 56
        32 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query2010 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 0 56
        49 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2057 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 47 30
        49 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3752 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 0 30
        32 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1601_0114 :
    rowColumnCheck integerGrams directData pair1601 114 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0114
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0114
      30 56 1 48 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1601.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0114
        1601 114 17 1 9 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 48 56
        40 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query3272
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 48 1 56
        57 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2058 ordered_query0123
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 1 48 30
        57 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3753 ordered_query3246
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 48 1 30
        40 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3800 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1601_0180 :
    rowColumnCheck integerGrams directData pair1601 180 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0180
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0180
      30 56 2 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1601.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0180
        1601 180 17 1 9 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 49 56
        168 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 49 2 56
        185 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2059 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 49 30
        185 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3754 ordered_query3313
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 2 30
        168 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1601_0245 :
    rowColumnCheck integerGrams directData pair1601 245 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0245
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0245
      30 56 3 50 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1601.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0245
        1601 245 17 1 9 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 50 56
        160 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2013 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 50 3 56
        177 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2060 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 50 30
        177 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query3380
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 3 30
        160 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1601_0309 :
    rowColumnCheck integerGrams directData pair1601 309 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0309
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0309
      30 56 4 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1601.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0309
        1601 309 17 1 9 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 51 56
        36 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 4 56
        53 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2061 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 51 30
        53 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 4 30
        36 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1601_0552 :
    rowColumnCheck integerGrams directData pair1601 552 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0552
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0552
      30 56 8 52 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1601.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0552
        1601 552 17 1 9 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 52 56
        100 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 8 56
        117 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query0592
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 8 52 30
        117 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3760 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 8 30
        100 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1601_0779 :
    rowColumnCheck integerGrams directData pair1601 779 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0779
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0779
      30 56 12 53 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1601.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0779
        1601 779 17 1 9 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 53 56
        96 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 53 12 56
        113 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2063 ordered_query0860
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 12 53 30
        113 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3764 ordered_query3581
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 12 30
        96 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1601_0990 :
    rowColumnCheck integerGrams directData pair1601 990 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair0990
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair0990
      30 56 16 54 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1601.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair0990
        1601 990 17 1 9 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 54 56
        34 1 30 28 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 16 56
        51 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2064 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 54 30
        51 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3768 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 16 30
        34 1 38 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3806 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1601_1320 :
    rowColumnCheck integerGrams directData pair1601 1320 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1320
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1320
      30 56 23 55 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1601.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1320
        1601 1320 17 1 9 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 55 56
        2 1 30 28 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 55 23 56
        19 2 9 8 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2065 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 55 30
        19 2 19 18 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3775 ordered_query3715
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 23 30
        2 1 38 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3807 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1601_1601 :
    rowColumnCheck integerGrams directData pair1601 1601 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1601
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1601
      30 56 30 56 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1601.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1601
        1601 1601 17 1 9 9 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 56 56
        0 0 30 56 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 30 56
        17 1 9 9 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 56 30
        17 1 19 19 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 30 30
        0 0 56 30 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3782 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1601_1833 :
    rowColumnCheck integerGrams directData pair1601 1833 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1833
      30 56 37 57 0
      0 0 0 0
      pair_query1601.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1833
        1601 1833 17 1 9 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 57 56
        33 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 37 56
        48 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2067 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 57 30
        48 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3789 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 37 30
        33 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_1863 :
    rowColumnCheck integerGrams directData pair1601 1863 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1863
      30 56 38 58 0
      0 0 0 0
      pair_query1601.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1863
        1601 1863 17 1 9 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 38 58 56
        41 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2048 ordered_query3942
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 58 38 56
        56 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2068 ordered_query2602
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 38 58 30
        56 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3790 ordered_query3916
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 58 38 30
        41 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3810 ordered_query2576
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_1892 :
    rowColumnCheck integerGrams directData pair1601 1892 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1892
      30 56 39 59 0
      0 0 0 0
      pair_query1601.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1892
        1601 1892 17 1 9 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 39 59 56
        169 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2049 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 59 39 56
        184 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2069 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 59 30
        184 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3791 ordered_query3983
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 39 30
        169 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3811 ordered_query2643
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_1920 :
    rowColumnCheck integerGrams directData pair1601 1920 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1920
      30 56 40 60 0
      0 0 0 0
      pair_query1601.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1920
        1601 1920 17 1 9 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 40 60 56
        161 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2050 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 60 40 56
        176 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2070 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 60 30
        176 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3792 ordered_query4050
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 40 30
        161 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3812 ordered_query2710
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_1947 :
    rowColumnCheck integerGrams directData pair1601 1947 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1947
      30 56 41 61 0
      0 0 0 0
      pair_query1601.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1947
        1601 1947 17 1 9 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 61 56
        37 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 61 41 56
        52 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2071 ordered_query2803
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 41 61 30
        52 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3793 ordered_query4117
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 41 30
        37 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3813 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_1973 :
    rowColumnCheck integerGrams directData pair1601 1973 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1973
      30 56 42 62 0
      0 0 0 0
      pair_query1601.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1973
        1601 1973 17 1 9 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 42 62 56
        101 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2052 ordered_query4210
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 62 42 56
        116 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2072 ordered_query2870
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 42 62 30
        116 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3794 ordered_query4184
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 62 42 30
        101 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3814 ordered_query2844
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1601_1998 :
    rowColumnCheck integerGrams directData pair1601 1998 = true := by
  apply row_decoded_column integerGrams directData pair1601 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1601 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1601 pair1998
      30 56 43 63 0
      0 0 0 0
      pair_query1601.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1601 pair1998
        1601 1998 17 1 9 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1601 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 43 63 56
        97 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2053 ordered_query4277
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 63 43 56
        112 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2073 ordered_query2937
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 43 63 30
        112 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3795 ordered_query4251
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 63 43 30
        97 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3815 ordered_query2911
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
