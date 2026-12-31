/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch003.coefficient_0739_2224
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0739_2224 :
    rowColumnCheck integerGrams directData pair0739 2224 = true := by
  apply row_decoded_column integerGrams directData pair0739 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0739 pair2224
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0739 pair2224
      12 13 57 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0739.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0739 pair2224
        739 2224 8 1 3 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0739 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 57 58 13
        80 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0861 ordered_query3899
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 58 57 13
        88 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0862 ordered_query3832
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 57 58 12
        88 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0928 ordered_query3898
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 58 57 12
        80 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0929 ordered_query3831
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0739_2243 :
    rowColumnCheck integerGrams directData pair0739 2243 = true := by
  apply row_decoded_column integerGrams directData pair0739 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0739 pair2243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0739 pair2243
      12 13 59 60 0
      0 0 0 0
      pair_query0739.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0739 pair2243
        739 2243 8 1 3 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0739 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 59 60 13
        216 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0863 ordered_query4033
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 60 59 13
        208 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0864 ordered_query3966
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 59 60 12
        208 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0930 ordered_query4032
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 60 59 12
        216 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0931 ordered_query3965
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_0002 :
    rowColumnCheck integerGrams directData pair0740 2 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0002
      12 14 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0740.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0002
        740 2 136 1 3 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 2 14
        64 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 0 14
        200 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 2 12
        200 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 0 12
        64 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0740_0069 :
    rowColumnCheck integerGrams directData pair0740 69 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0069
      12 14 1 3 0
      0 0 0 0
      pair_query0740.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0069
        740 69 136 1 3 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 3 14
        72 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 1 14
        192 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 3 12
        192 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 1 12
        72 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_0264 :
    rowColumnCheck integerGrams directData pair0740 264 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0264
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0264
      12 14 4 6 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0740.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0264
        740 264 136 1 3 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 6 14
        68 1 30 22 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 4 14
        204 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0810 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 6 12
        204 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 4 12
        68 1 32 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0740_0327 :
    rowColumnCheck integerGrams directData pair0740 327 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0327
      12 14 5 7 0
      0 0 0 0
      pair_query0740.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0327
        740 327 136 1 3 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 7 14
        76 2 24 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 5 14
        196 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 7 12
        196 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 5 12
        76 2 26 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_0510 :
    rowColumnCheck integerGrams directData pair0740 510 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0510
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0510
      12 14 8 10 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0740.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0510
        740 510 136 1 3 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 10 14
        4 1 30 22 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0812 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 8 14
        140 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0814 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 10 12
        140 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 8 12
        4 1 32 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0740_0569 :
    rowColumnCheck integerGrams directData pair0740 569 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0569
      12 14 9 11 0
      0 0 0 0
      pair_query0740.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0569
        740 569 136 1 3 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 9 11 14
        12 2 24 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0813 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 9 14
        132 2 24 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0815 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 11 12
        132 2 26 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0947 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 9 12
        12 2 26 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0615
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_0740 :
    rowColumnCheck integerGrams directData pair0740 740 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0740
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0740
      12 14 12 14 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0740.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0740
        740 740 136 1 3 3 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 14 14
        0 0 12 14 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 12 14
        136 1 3 3 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 14 12
        136 1 13 13 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 12 12
        0 0 14 12 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0952 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0950 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0740_0795 :
    rowColumnCheck integerGrams directData pair0740 795 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0795
      12 14 13 15 0
      0 0 0 0
      pair_query0740.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0795
        740 795 136 1 3 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 15 14
        8 1 3 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 13 14
        128 1 3 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 15 12
        128 1 23 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0933 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 13 12
        8 1 23 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0933 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_0954 :
    rowColumnCheck integerGrams directData pair0740 954 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair0954
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair0954
      12 14 16 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0740.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair0954
        740 954 136 1 3 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 16 18 14
        66 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0820 ordered_query1220
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 18 16 14
        202 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0822 ordered_query1086
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 16 18 12
        202 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0954 ordered_query1218
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 18 16 12
        66 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0956 ordered_query1084
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0740_1005 :
    rowColumnCheck integerGrams directData pair0740 1005 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1005
      12 14 17 19 0
      0 0 0 0
      pair_query0740.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1005
        740 1005 136 1 3 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 17 19 14
        74 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0821 ordered_query1287
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 19 17 14
        194 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0823 ordered_query1153
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 17 19 12
        194 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0955 ordered_query1285
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 19 17 12
        74 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0957 ordered_query1151
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_1290 :
    rowColumnCheck integerGrams directData pair0740 1290 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1290
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1290
      12 14 23 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0740.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1290
        740 1290 136 1 3 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 23 25 14
        98 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0827 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 25 23 14
        234 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0829 ordered_query1555
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 23 25 12
        234 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0961 ordered_query1687
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 23 12
        98 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query1553
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0740_1334 :
    rowColumnCheck integerGrams directData pair0740 1334 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1334
      12 14 24 26 0
      0 0 0 0
      pair_query0740.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1334
        740 1334 136 1 3 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 24 26 14
        106 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0828 ordered_query1756
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 26 24 14
        226 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0830 ordered_query1622
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 24 26 12
        226 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0962 ordered_query1754
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 26 24 12
        106 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0964 ordered_query1620
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_1577 :
    rowColumnCheck integerGrams directData pair0740 1577 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1577
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1577
      12 14 30 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0740.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1577
        740 1577 136 1 3 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 32 14
        96 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0834 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 32 30 14
        232 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0836 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 32 12
        232 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0968 ordered_query2156
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 30 12
        96 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0740_1614 :
    rowColumnCheck integerGrams directData pair0740 1614 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1614
      12 14 31 33 0
      0 0 0 0
      pair_query0740.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1614
        740 1614 136 1 3 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 31 33 14
        104 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0835 ordered_query2225
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 33 31 14
        224 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0837 ordered_query2091
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 31 33 12
        224 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0969 ordered_query2223
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 33 31 12
        104 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0971 ordered_query2089
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_1815 :
    rowColumnCheck integerGrams directData pair0740 1815 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1815
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1815
      12 14 37 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0740.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1815
        740 1815 136 1 3 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 37 39 14
        65 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0841 ordered_query2627
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 39 37 14
        201 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0843 ordered_query2493
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 37 39 12
        201 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0975 ordered_query2625
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 39 37 12
        65 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0977 ordered_query2491
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0740_1845 :
    rowColumnCheck integerGrams directData pair0740 1845 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair1845
      12 14 38 40 0
      0 0 0 0
      pair_query0740.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair1845
        740 1845 136 1 3 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 38 40 14
        73 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0842 ordered_query2694
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 40 38 14
        193 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0844 ordered_query2560
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 38 40 12
        193 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0976 ordered_query2692
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 40 38 12
        73 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0978 ordered_query2558
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0740_2070 :
    rowColumnCheck integerGrams directData pair0740 2070 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair2070
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair2070
      12 14 47 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0740.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair2070
        740 2070 136 1 3 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 47 49 14
        81 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0851 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 49 47 14
        217 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0853 ordered_query3163
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 47 49 12
        217 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0985 ordered_query3295
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 47 12
        81 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0987 ordered_query3161
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0740_2090 :
    rowColumnCheck integerGrams directData pair0740 2090 = true := by
  apply row_decoded_column integerGrams directData pair0740 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0740 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0740 pair2090
      12 14 48 50 0
      0 0 0 0
      pair_query0740.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0740 pair2090
        740 2090 136 1 3 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0740 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 48 50 14
        89 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0852 ordered_query3364
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 50 48 14
        209 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0854 ordered_query3230
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 48 50 12
        209 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0986 ordered_query3362
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 50 48 12
        89 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0988 ordered_query3228
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
