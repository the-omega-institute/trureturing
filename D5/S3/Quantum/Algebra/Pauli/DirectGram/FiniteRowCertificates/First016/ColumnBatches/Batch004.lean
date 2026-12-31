/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch004.coefficient_0954_2225
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0954_2225 :
    rowColumnCheck integerGrams directData pair0954 2225 = true := by
  apply row_decoded_column integerGrams directData pair0954 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0954 pair2225
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0954 pair2225
      16 18 57 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0954.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0954 pair2225
        954 2225 136 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0954 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 59 18
        18 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query3971
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 59 57 18
        154 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1131 ordered_query3837
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 57 59 16
        154 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1263 ordered_query3969
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 59 57 16
        18 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1265 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0954_2235 :
    rowColumnCheck integerGrams directData pair0954 2235 = true := by
  apply row_decoded_column integerGrams directData pair0954 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0954 pair2235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0954 pair2235
      16 18 58 60 0
      0 0 0 0
      pair_query0954.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0954 pair2235
        954 2235 136 1 4 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0954 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 60 18
        26 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1130 ordered_query4038
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 60 58 18
        146 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1132 ordered_query3904
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 58 60 16
        146 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1264 ordered_query4036
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 60 58 16
        26 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1266 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_0003 :
    rowColumnCheck integerGrams directData pair0955 3 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0003
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0003
      16 19 0 3 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0955.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0003
        955 3 128 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 3 19
        2 1 10 3 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1072 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 0 19
        130 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1075 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 3 16
        130 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 0 16
        2 1 13 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0520 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0955_0068 :
    rowColumnCheck integerGrams directData pair0955 68 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0068
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0068
      16 19 1 2 0
      0 0 0 0
      pair_query0955.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0068
        955 68 128 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 2 19
        10 2 10 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 1 19
        138 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 2 16
        138 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 1 16
        10 2 19 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_0265 :
    rowColumnCheck integerGrams directData pair0955 265 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0265
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0265
      16 19 4 7 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0955.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0265
        955 265 128 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 7 19
        6 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 4 19
        134 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1079 ordered_query0287
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 4 7 16
        134 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1277 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 4 16
        6 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0955_0326 :
    rowColumnCheck integerGrams directData pair0955 326 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0326
      16 19 5 6 0
      0 0 0 0
      pair_query0955.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0326
        955 326 128 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 6 19
        14 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1077 ordered_query0421
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 6 5 19
        142 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1078 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 6 16
        142 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1278 ordered_query0418
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 6 5 16
        14 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1279 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_0511 :
    rowColumnCheck integerGrams directData pair0955 511 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0511
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0511
      16 19 8 11 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0955.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0511
        955 511 128 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 11 19
        70 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 8 19
        198 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1083 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 11 16
        198 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1281 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 8 16
        70 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0955_0568 :
    rowColumnCheck integerGrams directData pair0955 568 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0568
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0568
      16 19 9 10 0
      0 0 0 0
      pair_query0955.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0568
        955 568 128 1 4 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 10 19
        78 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1081 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 9 19
        206 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1082 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 10 16
        206 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 9 16
        78 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_0741 :
    rowColumnCheck integerGrams directData pair0955 741 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0741
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0741
      16 19 12 15 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0955.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0741
        955 741 128 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 15 19
        66 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 15 12 19
        194 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1087 ordered_query0823
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 12 15 16
        194 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1285 ordered_query1021
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 12 16
        66 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0955_0794 :
    rowColumnCheck integerGrams directData pair0955 794 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0794
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0794
      16 19 13 14 0
      0 0 0 0
      pair_query0955.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0794
        955 794 128 1 4 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 14 19
        74 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query0957
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 14 13 19
        202 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1086 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 14 16
        202 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1286 ordered_query0954
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 14 13 16
        74 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1287 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_0955 :
    rowColumnCheck integerGrams directData pair0955 955 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair0955
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair0955
      16 19 16 19 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0955.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair0955
        955 955 128 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 19 19
        0 0 16 19 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 16 19
        128 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 19 16
        128 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 16 16
        0 0 19 16 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1289 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0955_1004 :
    rowColumnCheck integerGrams directData pair0955 1004 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1004
      16 19 17 18 0
      0 0 0 0
      pair_query0955.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1004
        955 1004 128 1 4 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 18 19
        8 1 4 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 17 19
        136 1 4 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 18 16
        136 1 34 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 17 16
        8 1 34 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_1291 :
    rowColumnCheck integerGrams directData pair0955 1291 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1291
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1291
      16 19 23 26 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0955.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1291
        955 1291 128 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 26 19
        32 1 30 23 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1095 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 23 19
        160 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1098 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 26 16
        160 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1296 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 23 16
        32 1 33 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1340 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0955_1333 :
    rowColumnCheck integerGrams directData pair0955 1333 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1333
      16 19 24 25 0
      0 0 0 0
      pair_query0955.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1333
        955 1333 128 1 4 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 25 19
        40 2 24 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 24 19
        168 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 25 16
        168 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1297 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 24 16
        40 2 27 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_1578 :
    rowColumnCheck integerGrams directData pair0955 1578 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1578
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1578
      16 19 30 33 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0955.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1578
        955 1578 128 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 33 19
        34 1 20 33 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 30 19
        162 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1105 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 33 16
        162 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1303 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 30 16
        34 1 23 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0950 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0955_1613 :
    rowColumnCheck integerGrams directData pair0955 1613 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1613
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1613
      16 19 31 32 0
      0 0 0 0
      pair_query0955.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1613
        955 1613 128 1 4 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 32 19
        42 2 20 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 31 19
        170 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 32 16
        170 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 31 16
        42 2 23 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1305 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_1816 :
    rowColumnCheck integerGrams directData pair0955 1816 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1816
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1816
      16 19 37 40 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0955.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1816
        955 1816 128 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 40 19
        3 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 40 37 19
        131 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1112 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 40 16
        131 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1310 ordered_query2696
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 37 16
        3 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1313 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0955_1844 :
    rowColumnCheck integerGrams directData pair0955 1844 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair1844
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair1844
      16 19 38 39 0
      0 0 0 0
      pair_query0955.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair1844
        955 1844 128 1 4 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 38 39 19
        11 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1110 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 39 38 19
        139 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1111 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 39 16
        139 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query2629
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 38 16
        11 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query2562
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0955_2071 :
    rowColumnCheck integerGrams directData pair0955 2071 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair2071
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair2071
      16 19 47 50 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0955.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair2071
        955 2071 128 1 4 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 47 50 19
        19 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1119 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 50 47 19
        147 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1122 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 50 16
        147 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1320 ordered_query3366
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 47 16
        19 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3165
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0955_2089 :
    rowColumnCheck integerGrams directData pair0955 2089 = true := by
  apply row_decoded_column integerGrams directData pair0955 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0955 pair2089
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0955 pair2089
      16 19 48 49 0
      0 0 0 0
      pair_query0955.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0955 pair2089
        955 2089 128 1 4 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0955 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 48 49 19
        27 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1120 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 49 48 19
        155 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1121 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 49 16
        155 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1321 ordered_query3299
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 48 16
        27 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query3232
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
