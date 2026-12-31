/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch005.coefficient_0265_2071
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0265_2071 :
    rowColumnCheck integerGrams directData pair0265 2071 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2071
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair2071
      4 7 47 50 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0265.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair2071
        265 2071 128 1 1 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 50 7
        21 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query3357
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 47 7
        149 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 50 4
        149 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 50 47 4
        21 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0519 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0265_2089 :
    rowColumnCheck integerGrams directData pair0265 2089 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2089
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair2089
      4 7 48 49 0
      0 0 0 0
      pair_query0265.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair2089
        265 2089 128 1 1 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 49 7
        29 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 48 7
        157 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query3223
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 48 49 4
        157 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0517 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 48 4
        29 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0518 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0265_2226 :
    rowColumnCheck integerGrams directData pair0265 2226 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2226
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair2226
      4 7 57 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0265.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair2226
        265 2226 128 1 1 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 60 7
        20 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query4027
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 57 7
        148 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query3826
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 57 60 4
        148 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0526 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 60 57 4
        20 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0529 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0265_2234 :
    rowColumnCheck integerGrams directData pair0265 2234 = true := by
  apply row_decoded_column integerGrams directData pair0265 pair2234
    2234 pair_query2234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0265 pair2234
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0265 pair2234
      4 7 58 59 0
      0 0 0 0
      pair_query0265.permutations pair_query2234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0265 pair2234
        265 2234 128 1 1 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0265 pair_query2234
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 59 7
        28 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query3960
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 58 7
        156 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query3893
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 58 59 4
        156 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0527 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 59 58 4
        28 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0528 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_0012 :
    rowColumnCheck integerGrams directData pair0266 12 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0012
      4 8 0 12 0
      0 0 0 0
      pair_query0266.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0012
        266 12 64 1 10 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 12 8
        4 1 10 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 0 8
        68 1 20 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 12 4
        68 1 10 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 0 4
        4 1 20 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_0079 :
    rowColumnCheck integerGrams directData pair0266 79 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0079
      4 8 1 13 0
      0 0 0 0
      pair_query0266.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0079
        266 79 64 1 10 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 13 8
        12 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 1 8
        76 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 13 4
        76 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 1 4
        12 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_0145 :
    rowColumnCheck integerGrams directData pair0266 145 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0145
      4 8 2 14 0
      0 0 0 0
      pair_query0266.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0145
        266 145 64 1 10 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 14 8
        140 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 2 8
        204 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 14 4
        204 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 2 4
        140 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_0210 :
    rowColumnCheck integerGrams directData pair0266 210 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0210
      4 8 3 15 0
      0 0 0 0
      pair_query0266.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0210
        266 210 64 1 10 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 15 8
        132 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 3 8
        196 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 15 4
        196 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 3 4
        132 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_0266 :
    rowColumnCheck integerGrams directData pair0266 266 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0266
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0266
      4 8 4 8 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query0266.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0266
        266 266 64 1 10 10 20
        (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 8 8
        0 0 4 8 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 4 8
        64 1 30 30 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 8 4
        64 1 20 20 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 4 4
        0 0 8 4 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0540 (by decide +kernel))
  · exact scalar047_04

theorem coefficient_0266_0329 :
    rowColumnCheck integerGrams directData pair0266 329 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0329
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0329
      4 8 5 9 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0266.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0329
        266 329 64 1 10 11 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 9 8
        8 1 1 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0273 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 5 8
        72 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0277 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 9 4
        72 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 5 4
        8 1 2 11 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0091 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0266_0391 :
    rowColumnCheck integerGrams directData pair0266 391 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0391
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0391
      4 8 6 10 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0266.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0391
        266 391 64 1 10 12 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 10 8
        136 1 1 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0274 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 6 8
        200 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0278 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 10 4
        200 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 6 4
        136 1 2 11 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0091 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0266_0452 :
    rowColumnCheck integerGrams directData pair0266 452 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0452
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0452
      4 8 7 11 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0266.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0452
        266 452 64 1 10 13 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 11 8
        128 1 1 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0275 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 7 8
        192 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0279 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 11 4
        192 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 7 4
        128 1 2 11 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0091 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0266_0958 :
    rowColumnCheck integerGrams directData pair0266 958 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair0958
      4 8 16 22 0
      0 0 0 0
      pair_query0266.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair0958
        266 958 64 1 10 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 22 8
        6 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 16 8
        70 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 22 4
        70 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 16 4
        6 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_1151 :
    rowColumnCheck integerGrams directData pair0266 1151 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1151
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair1151
      4 8 20 21 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0266.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair1151
        266 1151 64 1 10 14 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 21 8
        2 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 20 8
        66 2 9 19 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0289 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 21 4
        66 2 8 18 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 20 4
        2 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0266_1294 :
    rowColumnCheck integerGrams directData pair0266 1294 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair1294
      4 8 23 29 0
      0 0 0 0
      pair_query0266.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair1294
        266 1294 64 1 10 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 29 8
        38 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 23 8
        102 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 29 4
        102 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 23 4
        38 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_1459 :
    rowColumnCheck integerGrams directData pair0266 1459 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1459
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair1459
      4 8 27 28 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0266.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair1459
        266 1459 64 1 10 15 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 28 8
        34 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 27 8
        98 2 9 19 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 28 4
        98 2 8 18 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 27 4
        34 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0266_1581 :
    rowColumnCheck integerGrams directData pair0266 1581 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair1581
      4 8 30 36 0
      0 0 0 0
      pair_query0266.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair1581
        266 1581 64 1 10 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 36 8
        36 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 30 8
        100 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 36 4
        100 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 30 4
        36 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0266_1718 :
    rowColumnCheck integerGrams directData pair0266 1718 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1718
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair1718
      4 8 34 35 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0266.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair1718
        266 1718 64 1 10 16 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 35 8
        32 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0302 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 34 8
        96 2 9 19 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0303 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 35 4
        96 2 8 18 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 34 4
        32 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0266_1819 :
    rowColumnCheck integerGrams directData pair0266 1819 = true := by
  apply row_decoded_column integerGrams directData pair0266 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0266 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0266 pair1819
      4 8 37 43 0
      0 0 0 0
      pair_query0266.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0266 pair1819
        266 1819 64 1 10 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0266 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 43 8
        5 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 37 8
        69 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 43 4
        69 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 37 4
        5 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
