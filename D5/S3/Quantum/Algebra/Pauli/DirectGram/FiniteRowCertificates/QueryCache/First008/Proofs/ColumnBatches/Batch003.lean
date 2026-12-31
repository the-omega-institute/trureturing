/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch003.coefficient_0509_2224
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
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

theorem coefficient_0509_2224 :
    rowColumnCheck integerGrams directData pair0509 2224 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair2224
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair2224
      8 9 57 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair2224
        509 2224 8 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 58 9
        84 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query3895
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 57 9
        92 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query3828
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 57 58 8
        92 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0660 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 58 57 8
        84 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0661 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0509_2243 :
    rowColumnCheck integerGrams directData pair0509 2243 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair2243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair2243
      8 9 59 60 0
      0 0 0 0
      pair_query0509.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair2243
        509 2243 8 1 2 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 60 9
        220 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query4029
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 59 9
        212 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query3962
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 59 60 8
        212 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0662 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 60 59 8
        220 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0663 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0002 :
    rowColumnCheck integerGrams directData pair0510 2 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0002
      8 10 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0510.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0002
        510 2 136 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 2 10
        68 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 0 10
        204 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 2 8
        204 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 0 8
        68 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0510_0069 :
    rowColumnCheck integerGrams directData pair0510 69 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0069
      8 10 1 3 0
      0 0 0 0
      pair_query0510.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0069
        510 69 136 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 3 10
        76 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 1 10
        196 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 3 8
        196 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 1 8
        76 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0264 :
    rowColumnCheck integerGrams directData pair0510 264 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0264
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0264
      8 10 4 6 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0510.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0264
        510 264 136 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 6 10
        64 1 20 32 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 4 10
        200 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 6 8
        200 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 4 8
        64 1 22 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0510_0327 :
    rowColumnCheck integerGrams directData pair0510 327 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0327
      8 10 5 7 0
      0 0 0 0
      pair_query0510.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0327
        510 327 136 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 7 10
        72 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 5 10
        192 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 7 8
        192 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 5 8
        72 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0510 :
    rowColumnCheck integerGrams directData pair0510 510 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0510
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0510
      8 10 8 10 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0510.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0510
        510 510 136 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 10 10
        0 0 8 10 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 8 10
        136 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 10 8
        136 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 8 8
        0 0 10 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0678 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0510_0569 :
    rowColumnCheck integerGrams directData pair0510 569 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0569
      8 10 9 11 0
      0 0 0 0
      pair_query0510.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0569
        510 569 136 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 11 10
        8 1 2 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 9 10
        128 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 11 8
        128 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 9 8
        8 1 22 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0740 :
    rowColumnCheck integerGrams directData pair0510 740 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0740
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0740
      8 10 12 14 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0510.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0740
        510 740 136 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 14 10
        4 1 20 32 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 12 10
        140 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 14 8
        140 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 12 8
        4 1 22 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0510_0795 :
    rowColumnCheck integerGrams directData pair0510 795 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0795
      8 10 13 15 0
      0 0 0 0
      pair_query0510.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0795
        510 795 136 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 15 10
        12 2 20 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 13 10
        132 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 15 8
        132 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 13 8
        12 2 22 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0954 :
    rowColumnCheck integerGrams directData pair0510 954 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0954
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0954
      8 10 16 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0954
        510 954 136 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 18 10
        70 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1216
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 16 10
        206 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 18 8
        206 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0686 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 18 16 8
        70 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0688 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1005 :
    rowColumnCheck integerGrams directData pair0510 1005 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1005
      8 10 17 19 0
      0 0 0 0
      pair_query0510.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1005
        510 1005 136 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 19 10
        78 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1283
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 17 10
        198 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 19 8
        198 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0687 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 19 17 8
        78 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0689 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_1290 :
    rowColumnCheck integerGrams directData pair0510 1290 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1290
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1290
      8 10 23 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1290
        510 1290 136 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 25 10
        102 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1685
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 23 10
        238 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1551
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 23 25 8
        238 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0693 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 25 23 8
        102 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0695 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1334 :
    rowColumnCheck integerGrams directData pair0510 1334 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1334
      8 10 24 26 0
      0 0 0 0
      pair_query0510.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1334
        510 1334 136 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 26 10
        110 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1752
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 24 10
        230 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1618
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 24 26 8
        230 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0694 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 26 24 8
        110 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0696 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_1577 :
    rowColumnCheck integerGrams directData pair0510 1577 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1577
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1577
      8 10 30 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1577
        510 1577 136 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 32 10
        100 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2154
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 30 10
        236 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2020
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 30 32 8
        236 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0700 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 32 30 8
        100 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0702 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1614 :
    rowColumnCheck integerGrams directData pair0510 1614 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1614
      8 10 31 33 0
      0 0 0 0
      pair_query0510.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1614
        510 1614 136 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 33 10
        108 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2221
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 31 10
        228 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2087
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 31 33 8
        228 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0701 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 33 31 8
        108 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0703 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_1815 :
    rowColumnCheck integerGrams directData pair0510 1815 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1815
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1815
      8 10 37 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1815
        510 1815 136 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 39 10
        69 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2623
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 37 10
        205 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2489
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 37 39 8
        205 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0707 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 39 37 8
        69 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0709 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1845 :
    rowColumnCheck integerGrams directData pair0510 1845 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1845
      8 10 38 40 0
      0 0 0 0
      pair_query0510.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1845
        510 1845 136 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 40 10
        77 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2690
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 38 10
        197 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2556
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 38 40 8
        197 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0708 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 40 38 8
        77 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0710 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_2070 :
    rowColumnCheck integerGrams directData pair0510 2070 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2070
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair2070
      8 10 47 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair2070
        510 2070 136 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 49 10
        85 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3293
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 47 10
        221 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3159
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 47 49 8
        221 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0717 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 49 47 8
        85 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0719 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_2090 :
    rowColumnCheck integerGrams directData pair0510 2090 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair2090
      8 10 48 50 0
      0 0 0 0
      pair_query0510.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair2090
        510 2090 136 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 50 10
        93 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3360
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 48 10
        213 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3226
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 48 50 8
        213 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0718 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 50 48 8
        93 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0720 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
