/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch030
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch030.coefficient_1330_0124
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1330_0124 :
    rowColumnCheck integerGrams directData pair1330 124 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0124
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0124
      23 65 1 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0124
        1330 124 16 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 58 65
        42 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 1 65
        58 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 58 23
        58 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 1 23
        42 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0190 :
    rowColumnCheck integerGrams directData pair1330 190 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0190
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0190
      23 65 2 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0190
        1330 190 16 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 59 65
        170 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 2 65
        186 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 59 23
        186 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 2 23
        170 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0255 :
    rowColumnCheck integerGrams directData pair1330 255 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0255
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0255
      23 65 3 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0255
        1330 255 16 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 60 65
        162 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 3 65
        178 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 60 23
        178 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 3 23
        162 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0319 :
    rowColumnCheck integerGrams directData pair1330 319 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0319
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0319
      23 65 4 61 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0319
        1330 319 16 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 61 65
        38 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 4 65
        54 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1602 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 61 23
        54 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 4 23
        38 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4416 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0562 :
    rowColumnCheck integerGrams directData pair1330 562 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0562
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0562
      23 65 8 62 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0562
        1330 562 16 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 62 65
        102 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 8 65
        118 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 62 23
        118 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4363 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 8 23
        102 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_0789 :
    rowColumnCheck integerGrams directData pair1330 789 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair0789
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair0789
      23 65 12 63 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1330.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair0789
        1330 789 16 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 63 65
        98 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 12 65
        114 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 63 23
        114 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 12 23
        98 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1330_1000 :
    rowColumnCheck integerGrams directData pair1330 1000 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1000
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1000
      23 65 16 64 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1330.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1000
        1330 1000 16 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 64 65
        32 1 20 39 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 16 65
        48 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1605 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 64 23
        48 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4371 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 16 23
        32 1 29 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4419 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1330_1330 :
    rowColumnCheck integerGrams directData pair1330 1330 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1330
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1330
      23 65 23 65 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1330.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1330
        1330 1330 16 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 65 65
        0 0 23 65 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 23 65
        16 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 65 23
        16 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 23 23
        0 0 65 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4378 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1330_1611 :
    rowColumnCheck integerGrams directData pair1330 1611 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1611
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1611
      23 65 30 66 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1330.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1611
        1330 1611 16 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 66 65
        2 1 20 39 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 30 65
        18 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1607 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 66 23
        18 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4385 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 30 23
        2 1 29 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4421 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1330_1823 :
    rowColumnCheck integerGrams directData pair1330 1823 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1823
      23 65 37 47 0
      0 0 0 0
      pair_query1330.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1823
        1330 1823 16 1 8 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 47 65
        35 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 37 65
        51 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 47 23
        51 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 37 23
        35 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1853 :
    rowColumnCheck integerGrams directData pair1330 1853 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1853
      23 65 38 48 0
      0 0 0 0
      pair_query1330.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1853
        1330 1853 16 1 8 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 48 65
        43 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 38 65
        59 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 48 23
        59 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4393 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 38 23
        43 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1882 :
    rowColumnCheck integerGrams directData pair1330 1882 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1882
      23 65 39 49 0
      0 0 0 0
      pair_query1330.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1882
        1330 1882 16 1 8 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 49 65
        171 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 39 65
        187 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 49 23
        187 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 39 23
        171 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1910 :
    rowColumnCheck integerGrams directData pair1330 1910 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1910
      23 65 40 50 0
      0 0 0 0
      pair_query1330.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1910
        1330 1910 16 1 8 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 50 65
        163 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 40 65
        179 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 50 23
        179 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 40 23
        163 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1937 :
    rowColumnCheck integerGrams directData pair1330 1937 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1937
      23 65 41 51 0
      0 0 0 0
      pair_query1330.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1937
        1330 1937 16 1 8 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 51 65
        39 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 41 65
        55 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 51 23
        55 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 41 23
        39 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4406 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1963 :
    rowColumnCheck integerGrams directData pair1330 1963 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1963
      23 65 42 52 0
      0 0 0 0
      pair_query1330.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1963
        1330 1963 16 1 8 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 52 65
        103 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 42 65
        119 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 52 23
        119 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4397 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 42 23
        103 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4407 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_1988 :
    rowColumnCheck integerGrams directData pair1330 1988 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair1988
      23 65 43 53 0
      0 0 0 0
      pair_query1330.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair1988
        1330 1988 16 1 8 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 53 65
        99 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 43 65
        115 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 53 23
        115 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 43 23
        99 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_2012 :
    rowColumnCheck integerGrams directData pair1330 2012 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair2012
      23 65 44 54 0
      0 0 0 0
      pair_query1330.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair2012
        1330 2012 16 1 8 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 54 65
        33 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 44 65
        49 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 54 23
        49 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 44 23
        33 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_2035 :
    rowColumnCheck integerGrams directData pair1330 2035 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair2035
      23 65 45 55 0
      0 0 0 0
      pair_query1330.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair2035
        1330 2035 16 1 8 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 55 65
        1 1 8 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 45 65
        17 1 8 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 55 23
        17 1 38 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 45 23
        1 1 38 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1330_2057 :
    rowColumnCheck integerGrams directData pair1330 2057 = true := by
  apply row_decoded_column integerGrams directData pair1330 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1330 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1330 pair2057
      23 65 46 56 0
      0 0 0 0
      pair_query1330.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1330 pair2057
        1330 2057 16 1 8 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1330 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 56 65
        3 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 46 65
        19 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 56 23
        19 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 46 23
        3 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
