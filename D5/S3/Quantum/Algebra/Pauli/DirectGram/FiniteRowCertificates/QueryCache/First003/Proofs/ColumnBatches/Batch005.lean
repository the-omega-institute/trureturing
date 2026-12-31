/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch005.coefficient_0202_1817
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0202_1817 :
    rowColumnCheck integerGrams directData pair0202 1817 = true := by
  apply row_decoded_column integerGrams directData pair0202 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1817
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0202 pair1817
      3 7 37 41 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0202.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0202 pair1817
        202 1817 4 1 3 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 41 7
        129 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query2754
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 37 7
        133 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query2486
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 37 41 3
        133 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0506 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 41 37 3
        129 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0510 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0202_1954 :
    rowColumnCheck integerGrams directData pair0202 1954 = true := by
  apply row_decoded_column integerGrams directData pair0202 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair1954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0202 pair1954
      3 7 42 43 0
      0 0 0 0
      pair_query0202.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0202 pair1954
        202 1954 4 1 3 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0202 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 43 7
        197 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query2888
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 42 7
        193 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query2821
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 42 43 3
        193 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0511 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 43 42 3
        197 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0512 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0202_2072 :
    rowColumnCheck integerGrams directData pair0202 2072 = true := by
  apply row_decoded_column integerGrams directData pair0202 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2072
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0202 pair2072
      3 7 47 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0202.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0202 pair2072
        202 2072 4 1 3 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 51 7
        145 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query3424
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 47 7
        149 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 51 3
        149 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 51 47 3
        145 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0520 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0202_2159 :
    rowColumnCheck integerGrams directData pair0202 2159 = true := by
  apply row_decoded_column integerGrams directData pair0202 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0202 pair2159
      3 7 52 53 0
      0 0 0 0
      pair_query0202.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0202 pair2159
        202 2159 4 1 3 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 53 7
        213 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query3558
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 52 7
        209 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query3491
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 52 53 3
        209 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0521 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 53 52 3
        213 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0522 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0202_2227 :
    rowColumnCheck integerGrams directData pair0202 2227 = true := by
  apply row_decoded_column integerGrams directData pair0202 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2227
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0202 pair2227
      3 7 57 61 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0202.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0202 pair2227
        202 2227 4 1 3 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 61 7
        144 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query4094
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 57 7
        148 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query3826
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 57 61 3
        148 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0526 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 61 57 3
        144 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0530 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0202_2264 :
    rowColumnCheck integerGrams directData pair0202 2264 = true := by
  apply row_decoded_column integerGrams directData pair0202 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0202 pair2264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0202 pair2264
      3 7 62 63 0
      0 0 0 0
      pair_query0202.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0202 pair2264
        202 2264 4 1 3 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0202 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 63 7
        212 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query4228
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 62 7
        208 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query4161
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 62 63 3
        208 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0531 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 63 62 3
        212 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0532 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0203_0011 :
    rowColumnCheck integerGrams directData pair0203 11 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0011
    11 pair_query0011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0011
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0011
      3 8 0 11 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0203.permutations pair_query0011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0011
        203 11 196 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0011
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 11 8
        128 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 0 8
        68 1 3 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0212 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 11 3
        68 1 10 13 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 0 3
        128 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0203_0076 :
    rowColumnCheck integerGrams directData pair0203 76 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0076
    76 pair_query0076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0076
      3 8 1 10 0
      0 0 0 0
      pair_query0203.permutations pair_query0076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0076
        203 76 196 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0076
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 10 8
        136 1 30 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 1 8
        76 2 9 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 10 3
        76 2 10 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 1 3
        136 1 2 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0203_0140 :
    rowColumnCheck integerGrams directData pair0203 140 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0140
    140 pair_query0140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0140
      3 8 2 9 0
      0 0 0 0
      pair_query0203.permutations pair_query0140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0140
        203 140 196 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0140
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 9 8
        8 1 30 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 2 8
        204 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 9 3
        204 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 2 3
        8 1 2 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0203_0203 :
    rowColumnCheck integerGrams directData pair0203 203 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0203
    203 pair_query0203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0203
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0203
      3 8 3 8 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0203.permutations pair_query0203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0203
        203 203 196 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0203
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 8 8
        0 0 3 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0204 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 3 8
        196 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 8 3
        196 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 3 3
        0 0 8 3 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0539 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0203_0273 :
    rowColumnCheck integerGrams directData pair0203 273 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0273
    273 pair_query0273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0273
      3 8 4 15 0
      0 0 0 0
      pair_query0203.permutations pair_query0273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0273
        203 273 196 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0273
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 15 8
        132 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 4 8
        64 1 3 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 15 3
        64 1 20 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0813 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 4 3
        132 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0203_0334 :
    rowColumnCheck integerGrams directData pair0203 334 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0334
    334 pair_query0334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0334
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0334
      3 8 5 14 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0203.permutations pair_query0334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0334
        203 334 196 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0334
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 14 8
        140 2 9 25 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 5 8
        72 2 9 25 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 14 3
        72 2 20 18 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 5 3
        140 2 20 18 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0203_0394 :
    rowColumnCheck integerGrams directData pair0203 394 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0394
    394 pair_query0394.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0394
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0394
      3 8 6 13 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0203.permutations pair_query0394.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0394
        203 394 196 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0394
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 13 8
        12 2 9 25 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 6 8
        200 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0214 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 13 3
        200 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 6 3
        12 2 20 18 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0203_0453 :
    rowColumnCheck integerGrams directData pair0203 453 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair0453
    453 pair_query0453.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair0453
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair0453
      3 8 7 12 0
      0 0 0 0
      pair_query0203.permutations pair_query0453.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair0453
        203 453 196 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query0453
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 12 8
        4 1 3 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 7 8
        192 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 12 3
        192 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 7 3
        4 1 20 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0813 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0203_1104 :
    rowColumnCheck integerGrams directData pair0203 1104 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair1104
    1104 pair_query1104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1104
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair1104
      3 8 19 21 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0203.permutations pair_query1104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair1104
        203 1104 196 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query1104
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 21 8
        2 1 3 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 19 8
        198 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 21 3
        198 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 19 3
        2 1 5 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0213 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0203_1419 :
    rowColumnCheck integerGrams directData pair0203 1419 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair1419
    1419 pair_query1419.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1419
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair1419
      3 8 26 28 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0203.permutations pair_query1419.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair1419
        203 1419 196 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query1419
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 28 8
        34 1 3 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 26 8
        230 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0229 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 28 3
        230 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 26 3
        34 1 5 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0213 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0203_1685 :
    rowColumnCheck integerGrams directData pair0203 1685 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair1685
    1685 pair_query1685.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1685
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair1685
      3 8 33 35 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0203.permutations pair_query1685.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair1685
        203 1685 196 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query1685
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 35 8
        32 1 3 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 33 8
        228 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0236 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 35 3
        228 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 33 3
        32 1 5 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0213 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0203_1902 :
    rowColumnCheck integerGrams directData pair0203 1902 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair1902
    1902 pair_query1902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair1902
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair1902
      3 8 40 42 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0203.permutations pair_query1902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair1902
        203 1902 196 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query1902
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 42 8
        1 1 3 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 40 8
        197 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0243 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 42 3
        197 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 40 3
        1 1 5 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0213 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0203_2127 :
    rowColumnCheck integerGrams directData pair0203 2127 = true := by
  apply row_decoded_column integerGrams directData pair0203 pair2127
    2127 pair_query2127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0203 pair2127
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0203 pair2127
      3 8 50 52 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0203.permutations pair_query2127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0203 pair2127
        203 2127 196 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0203 pair_query2127
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 52 8
        17 1 3 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 50 8
        213 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0253 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 52 3
        213 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 50 3
        17 1 5 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0213 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
