/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch004.coefficient_0264_2090
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0264_2090 :
    rowColumnCheck integerGrams directData pair0264 2090 = true := by
  apply row_decoded_column integerGrams directData pair0264 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0264 pair2090
      4 6 48 50 0
      0 0 0 0
      pair_query0264.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0264 pair2090
        264 2090 136 1 1 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 50 6
        29 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 48 6
        149 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 50 4
        149 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 48 4
        29 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0264_2225 :
    rowColumnCheck integerGrams directData pair0264 2225 = true := by
  apply row_decoded_column integerGrams directData pair0264 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2225
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0264 pair2225
      4 6 57 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0264.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0264 pair2225
        264 2225 136 1 1 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 59 6
        20 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 57 6
        156 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 59 4
        156 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 57 4
        20 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0264_2235 :
    rowColumnCheck integerGrams directData pair0264 2235 = true := by
  apply row_decoded_column integerGrams directData pair0264 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0264 pair2235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0264 pair2235
      4 6 58 60 0
      0 0 0 0
      pair_query0264.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0264 pair2235
        264 2235 136 1 1 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0264 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 60 6
        28 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 58 6
        148 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 60 4
        148 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 58 4
        28 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_0003 :
    rowColumnCheck integerGrams directData pair0265 3 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0003
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0003
      4 7 0 3 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0265.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0003
        265 3 128 1 1 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 3 7
        4 1 10 3 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 0 7
        132 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0271 ordered_query0007
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 0 3 4
        132 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0469 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 0 4
        4 1 13 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0520 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0265_0068 :
    rowColumnCheck integerGrams directData pair0265 68 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0068
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0068
      4 7 1 2 0
      0 0 0 0
      pair_query0265.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0068
        265 68 128 1 1 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 2 7
        12 2 10 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 1 7
        140 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query0074
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 1 2 4
        140 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0470 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 1 4
        12 2 19 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0471 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_0265 :
    rowColumnCheck integerGrams directData pair0265 265 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0265
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0265
      4 7 4 7 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0265.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0265
        265 265 128 1 1 1 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 7 7
        0 0 4 7 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 4 7
        128 1 1 1 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 7 4
        128 1 11 11 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 4 4
        0 0 7 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0473 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0265_0326 :
    rowColumnCheck integerGrams directData pair0265 326 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0326
      4 7 5 6 0
      0 0 0 0
      pair_query0265.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0326
        265 326 128 1 1 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 6 7
        8 1 1 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 5 7
        136 1 1 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 6 4
        136 1 31 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 5 4
        8 1 31 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1251 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_0511 :
    rowColumnCheck integerGrams directData pair0265 511 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0511
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0511
      4 7 8 11 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0265.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0511
        265 511 128 1 1 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 11 7
        64 1 30 23 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 8 7
        192 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0279 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 11 4
        192 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 8 4
        64 1 33 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0480 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1340 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0265_0568 :
    rowColumnCheck integerGrams directData pair0265 568 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0568
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0568
      4 7 9 10 0
      0 0 0 0
      pair_query0265.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0568
        265 568 128 1 1 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 10 7
        72 2 24 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query0677
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 9 7
        200 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 10 4
        200 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 10 9 4
        72 2 27 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0479 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_0741 :
    rowColumnCheck integerGrams directData pair0265 741 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0741
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0741
      4 7 12 15 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0265.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0741
        265 741 128 1 1 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 15 7
        68 1 20 33 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1012
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 12 7
        196 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0283 ordered_query0811
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 12 15 4
        196 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0481 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 15 12 4
        68 1 23 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0484 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0950 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0265_0794 :
    rowColumnCheck integerGrams directData pair0265 794 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0794
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0794
      4 7 13 14 0
      0 0 0 0
      pair_query0265.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0794
        265 794 128 1 1 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 14 7
        76 2 20 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query0945
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 13 7
        204 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query0878
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 13 14 4
        204 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0482 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 14 13 4
        76 2 23 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0483 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_0955 :
    rowColumnCheck integerGrams directData pair0265 955 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair0955
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair0955
      4 7 16 19 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0265.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair0955
        265 955 128 1 1 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 19 7
        6 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1280
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 16 7
        134 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1079
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 16 19 4
        134 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0485 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 19 16 4
        6 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0488 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0265_1004 :
    rowColumnCheck integerGrams directData pair0265 1004 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1004
      4 7 17 18 0
      0 0 0 0
      pair_query0265.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1004
        265 1004 128 1 1 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 18 7
        14 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query1213
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 17 7
        142 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query1146
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 17 18 4
        142 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0486 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 18 17 4
        14 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0487 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_1291 :
    rowColumnCheck integerGrams directData pair0265 1291 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1291
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1291
      4 7 23 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0265.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1291
        265 1291 128 1 1 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 26 7
        38 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1749
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 23 7
        166 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1548
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 23 26 4
        166 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0492 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 26 23 4
        38 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0495 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0265_1333 :
    rowColumnCheck integerGrams directData pair0265 1333 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1333
      4 7 24 25 0
      0 0 0 0
      pair_query0265.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1333
        265 1333 128 1 1 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 25 7
        46 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query1682
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 24 7
        174 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query1615
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 24 25 4
        174 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0493 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 25 24 4
        46 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0494 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_1578 :
    rowColumnCheck integerGrams directData pair0265 1578 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1578
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1578
      4 7 30 33 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0265.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1578
        265 1578 128 1 1 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 33 7
        36 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query2218
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 30 7
        164 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query2017
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 30 33 4
        164 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0499 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 33 30 4
        36 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0502 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0265_1613 :
    rowColumnCheck integerGrams directData pair0265 1613 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1613
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1613
      4 7 31 32 0
      0 0 0 0
      pair_query0265.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1613
        265 1613 128 1 1 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 32 7
        44 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query2151
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 31 7
        172 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query2084
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 31 32 4
        172 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0500 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 32 31 4
        44 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0501 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_1816 :
    rowColumnCheck integerGrams directData pair0265 1816 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1816
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1816
      4 7 37 40 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0265.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1816
        265 1816 128 1 1 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 40 7
        5 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query2687
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 37 7
        133 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query2486
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 37 40 4
        133 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0506 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 40 37 4
        5 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0509 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0265_1844 :
    rowColumnCheck integerGrams directData pair0265 1844 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair1844
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair1844
      4 7 38 39 0
      0 0 0 0
      pair_query0265.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair1844
        265 1844 128 1 1 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 39 7
        13 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query2620
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 38 7
        141 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query2553
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 38 39 4
        141 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0507 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 39 38 4
        13 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0508 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
