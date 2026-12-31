/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch035
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch035.coefficient_0180_1601
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0180_1601 :
    rowColumnCheck integerGrams directData pair0180 1601 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1601
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1601
      2 49 30 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0180.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1601
        180 1601 17 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 56 49
        168 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 30 49
        185 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 56 2
        185 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 30 2
        168 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0180_1833 :
    rowColumnCheck integerGrams directData pair0180 1833 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1833
      2 49 37 57 0
      0 0 0 0
      pair_query0180.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1833
        180 1833 17 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 57 49
        137 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 37 49
        152 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 57 2
        152 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 37 2
        137 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1863 :
    rowColumnCheck integerGrams directData pair0180 1863 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1863
      2 49 38 58 0
      0 0 0 0
      pair_query0180.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1863
        180 1863 17 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 58 49
        129 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 38 49
        144 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 58 2
        144 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 38 2
        129 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1892 :
    rowColumnCheck integerGrams directData pair0180 1892 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1892
      2 49 39 59 0
      0 0 0 0
      pair_query0180.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1892
        180 1892 17 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 59 49
        1 1 2 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 39 49
        16 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 59 2
        16 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 39 2
        1 1 22 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1920 :
    rowColumnCheck integerGrams directData pair0180 1920 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1920
      2 49 40 60 0
      0 0 0 0
      pair_query0180.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1920
        180 1920 17 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 60 49
        9 2 8 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 40 49
        24 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 60 2
        24 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 40 2
        9 2 22 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1947 :
    rowColumnCheck integerGrams directData pair0180 1947 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1947
      2 49 41 61 0
      0 0 0 0
      pair_query0180.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1947
        180 1947 17 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 61 49
        141 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 41 49
        156 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 61 2
        156 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 41 2
        141 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1973 :
    rowColumnCheck integerGrams directData pair0180 1973 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1973
      2 49 42 62 0
      0 0 0 0
      pair_query0180.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1973
        180 1973 17 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 62 49
        205 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 42 49
        220 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 62 2
        220 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 42 2
        205 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3345 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_1998 :
    rowColumnCheck integerGrams directData pair0180 1998 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair1998
      2 49 43 63 0
      0 0 0 0
      pair_query0180.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair1998
        180 1998 17 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 63 49
        201 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 43 49
        216 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 63 2
        216 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 43 2
        201 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_2022 :
    rowColumnCheck integerGrams directData pair0180 2022 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair2022
      2 49 44 64 0
      0 0 0 0
      pair_query0180.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair2022
        180 2022 17 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 64 49
        139 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 44 49
        154 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 64 2
        154 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 44 2
        139 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3347 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_2045 :
    rowColumnCheck integerGrams directData pair0180 2045 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair2045
      2 49 45 65 0
      0 0 0 0
      pair_query0180.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair2045
        180 2045 17 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 65 49
        171 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 45 49
        186 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 65 2
        186 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 45 2
        171 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0180_2067 :
    rowColumnCheck integerGrams directData pair0180 2067 = true := by
  apply row_decoded_column integerGrams directData pair0180 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0180 pair2067
      2 49 46 66 0
      0 0 0 0
      pair_query0180.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0180 pair2067
        180 2067 17 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 66 49
        169 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 46 49
        184 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 66 2
        184 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 46 2
        169 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0048 :
    rowColumnCheck integerGrams directData pair0181 48 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0048
    48 pair_query0048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0048
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0048
      2 50 0 48 0
      0 0 0 0
      pair_query0181.permutations pair_query0048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0048
        181 48 25 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0048
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 48 50
        136 1 10 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 0 50
        145 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 48 2
        145 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 0 2
        136 1 38 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0113 :
    rowColumnCheck integerGrams directData pair0181 113 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0113
    113 pair_query0113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0113
      2 50 1 47 0
      0 0 0 0
      pair_query0181.permutations pair_query0113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0113
        181 113 25 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0113
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 47 50
        128 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 1 50
        153 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 47 2
        153 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 1 2
        128 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0181 :
    rowColumnCheck integerGrams directData pair0181 181 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0181
    181 pair_query0181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0181
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0181
      2 50 2 50 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0181.permutations pair_query0181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0181
        181 181 25 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0181
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 50 50
        0 0 2 50 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 2 50
        25 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 50 2
        25 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 2 2
        0 0 50 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3352 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0181_0244 :
    rowColumnCheck integerGrams directData pair0181 244 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0244
    244 pair_query0244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0244
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0244
      2 50 3 49 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0181.permutations pair_query0244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0244
        181 244 25 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0244
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 49 50
        8 1 20 28 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 3 50
        17 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 49 2
        17 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 3 2
        8 1 38 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3399 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0181_0371 :
    rowColumnCheck integerGrams directData pair0181 371 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0371
    371 pair_query0371.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0371
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0371
      2 50 5 51 0
      0 0 0 0
      pair_query0181.permutations pair_query0371.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0371
        181 371 25 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0371
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 51 50
        132 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 5 50
        157 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0385
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 5 51 2
        157 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3355 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 5 2
        132 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3401 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0610 :
    rowColumnCheck integerGrams directData pair0181 610 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0610
    610 pair_query0610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0610
      2 50 9 52 0
      0 0 0 0
      pair_query0181.permutations pair_query0610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0610
        181 610 25 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0610
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 52 50
        196 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 9 50
        221 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0653
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 9 52 2
        221 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3359 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 9 2
        196 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3402 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_0833 :
    rowColumnCheck integerGrams directData pair0181 833 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair0833
    833 pair_query0833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair0833
      2 50 13 53 0
      0 0 0 0
      pair_query0181.permutations pair_query0833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair0833
        181 833 25 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0833
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 53 50
        192 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 13 50
        217 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 53 2
        217 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3363 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 13 2
        192 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0181_1040 :
    rowColumnCheck integerGrams directData pair0181 1040 = true := by
  apply row_decoded_column integerGrams directData pair0181 pair1040
    1040 pair_query1040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0181 pair1040
      2 50 17 54 0
      0 0 0 0
      pair_query0181.permutations pair_query1040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0181 pair1040
        181 1040 25 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1040
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 54 50
        130 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 17 50
        155 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 54 2
        155 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3367 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 17 2
        130 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
