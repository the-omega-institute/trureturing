/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch018
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch018.coefficient_1310_0299
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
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

theorem coefficient_1310_0299 :
    rowColumnCheck integerGrams directData pair1310 299 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0299
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0299
      23 45 4 41 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0299
        1310 299 1 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 41 45
        38 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 4 45
        39 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 41 23
        39 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 4 23
        38 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0542 :
    rowColumnCheck integerGrams directData pair1310 542 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0542
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0542
      23 45 8 42 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0542
        1310 542 1 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 42 45
        102 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 8 45
        103 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 42 23
        103 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 8 23
        102 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0769 :
    rowColumnCheck integerGrams directData pair1310 769 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0769
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0769
      23 45 12 43 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1310.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0769
        1310 769 1 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 43 45
        98 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 12 45
        99 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 43 23
        99 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 12 23
        98 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1310_0980 :
    rowColumnCheck integerGrams directData pair1310 980 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair0980
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair0980
      23 45 16 44 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1310.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair0980
        1310 980 1 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 44 45
        32 1 20 37 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 16 45
        33 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1585 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 44 23
        33 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3031 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 16 23
        32 1 27 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3059 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1310_1310 :
    rowColumnCheck integerGrams directData pair1310 1310 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair1310
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair1310
      23 45 23 45 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1310.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair1310
        1310 1310 1 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 45 45
        0 0 23 45 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 23 45
        1 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 45 23
        1 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 23 23
        0 0 45 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3038 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1310_1591 :
    rowColumnCheck integerGrams directData pair1310 1591 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair1591
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair1591
      23 45 30 46 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1310.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair1591
        1310 1591 1 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 46 45
        2 1 20 37 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 30 45
        3 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1587 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 46 23
        3 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 30 23
        2 1 27 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3061 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1310_2078 :
    rowColumnCheck integerGrams directData pair1310 2078 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2078
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2078
      23 45 47 57 0
      0 0 0 0
      pair_query1310.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2078
        1310 2078 1 1 8 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 57 45
        51 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 47 45
        50 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 57 23
        50 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 47 23
        51 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2098 :
    rowColumnCheck integerGrams directData pair1310 2098 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2098
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2098
      23 45 48 58 0
      0 0 0 0
      pair_query1310.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2098
        1310 2098 1 1 8 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 58 45
        59 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 48 45
        58 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 58 23
        58 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 48 23
        59 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2117 :
    rowColumnCheck integerGrams directData pair1310 2117 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2117
      23 45 49 59 0
      0 0 0 0
      pair_query1310.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2117
        1310 2117 1 1 8 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 59 45
        187 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 49 45
        186 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 59 23
        186 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 49 23
        187 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2135 :
    rowColumnCheck integerGrams directData pair1310 2135 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2135
      23 45 50 60 0
      0 0 0 0
      pair_query1310.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2135
        1310 2135 1 1 8 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 60 45
        179 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 50 45
        178 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 60 23
        178 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 50 23
        179 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2152 :
    rowColumnCheck integerGrams directData pair1310 2152 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2152
      23 45 51 61 0
      0 0 0 0
      pair_query1310.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2152
        1310 2152 1 1 8 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 61 45
        55 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 51 45
        54 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 61 23
        54 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 51 23
        55 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2168 :
    rowColumnCheck integerGrams directData pair1310 2168 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2168
      23 45 52 62 0
      0 0 0 0
      pair_query1310.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2168
        1310 2168 1 1 8 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 62 45
        119 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 52 45
        118 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 62 23
        118 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 52 23
        119 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2183 :
    rowColumnCheck integerGrams directData pair1310 2183 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2183
      23 45 53 63 0
      0 0 0 0
      pair_query1310.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2183
        1310 2183 1 1 8 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 63 45
        115 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 53 45
        114 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 63 23
        114 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 53 23
        115 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2197 :
    rowColumnCheck integerGrams directData pair1310 2197 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2197
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2197
      23 45 54 64 0
      0 0 0 0
      pair_query1310.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2197
        1310 2197 1 1 8 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 64 45
        49 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 54 45
        48 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 64 23
        48 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 54 23
        49 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2210 :
    rowColumnCheck integerGrams directData pair1310 2210 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2210
      23 45 55 65 0
      0 0 0 0
      pair_query1310.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2210
        1310 2210 1 1 8 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 65 45
        17 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 55 45
        16 1 8 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 65 23
        16 1 38 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 55 23
        17 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1310_2222 :
    rowColumnCheck integerGrams directData pair1310 2222 = true := by
  apply row_decoded_column integerGrams directData pair1310 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1310 pair2222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1310 pair2222
      23 45 56 66 0
      0 0 0 0
      pair_query1310.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1310 pair2222
        1310 2222 1 1 8 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1310 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 66 45
        19 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 56 45
        18 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 66 23
        18 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 56 23
        19 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_0044 :
    rowColumnCheck integerGrams directData pair1311 44 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair0044
    44 pair_query0044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair0044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair0044
      23 46 0 44 0
      0 0 0 0
      pair_query1311.permutations pair_query0044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair0044
        1311 44 3 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query0044
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 44 46
        34 1 10 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 0 46
        33 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 44 23
        33 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3082 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 0 23
        34 1 37 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_0973 :
    rowColumnCheck integerGrams directData pair1311 973 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair0973
    973 pair_query0973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair0973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair0973
      23 46 16 37 0
      0 0 0 0
      pair_query1311.permutations pair_query0973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair0973
        1311 973 3 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query0973
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 37 46
        32 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 16 46
        35 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 37 23
        35 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 16 23
        32 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1311_1024 :
    rowColumnCheck integerGrams directData pair1311 1024 = true := by
  apply row_decoded_column integerGrams directData pair1311 pair1024
    1024 pair_query1024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1311 pair1024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1311 pair1024
      23 46 17 38 0
      0 0 0 0
      pair_query1311.permutations pair_query1024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1311 pair1024
        1311 1024 3 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1311 pair_query1024
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 38 46
        40 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 17 46
        43 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 38 23
        43 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3099 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 17 23
        40 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3120 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
