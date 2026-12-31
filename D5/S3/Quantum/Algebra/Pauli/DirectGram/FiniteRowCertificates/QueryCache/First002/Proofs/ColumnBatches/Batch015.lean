/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch015.coefficient_0149_1505
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0149_1505 :
    rowColumnCheck integerGrams directData pair0149 1505 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1505
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair1505
      2 18 28 35 0
      0 0 0 0
      pair_query0149.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair1505
        149 1505 2 1 2 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 35 18
        238 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query2363
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 28 18
        236 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query1894
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 28 35 2
        236 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1234 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 35 28 2
        238 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1241 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0149_1544 :
    rowColumnCheck integerGrams directData pair0149 1544 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair1544
      2 18 29 36 0
      0 0 0 0
      pair_query0149.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair1544
        149 1544 2 1 2 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 36 18
        234 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query2430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 29 18
        232 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query1961
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 29 36 2
        232 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1235 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 36 29 2
        234 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1242 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0149_1820 :
    rowColumnCheck integerGrams directData pair0149 1820 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1820
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair1820
      2 18 37 44 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0149.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair1820
        149 1820 2 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 44 18
        137 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 37 18
        139 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 44 2
        139 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1243 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 37 2
        137 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1250 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0149_2026 :
    rowColumnCheck integerGrams directData pair0149 2026 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair2026
      2 18 45 46 0
      0 0 0 0
      pair_query0149.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair2026
        149 2026 2 1 2 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 46 18
        171 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query3100
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 45 18
        169 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 46 2
        169 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1251 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 46 45 2
        171 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1252 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0149_2075 :
    rowColumnCheck integerGrams directData pair0149 2075 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2075
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair2075
      2 18 47 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0149.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair2075
        149 2075 2 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 54 18
        153 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 47 18
        155 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query3167
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 47 54 2
        155 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1253 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 47 2
        153 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0149_2201 :
    rowColumnCheck integerGrams directData pair0149 2201 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair2201
      2 18 55 56 0
      0 0 0 0
      pair_query0149.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair2201
        149 2201 2 1 2 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 56 18
        187 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3770
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 55 18
        185 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3703
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 55 56 2
        185 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1261 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 56 55 2
        187 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1262 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0149_2230 :
    rowColumnCheck integerGrams directData pair0149 2230 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2230
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair2230
      2 18 57 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0149.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair2230
        149 2230 2 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 64 18
        152 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 57 18
        154 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query3837
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 57 64 2
        154 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1263 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 57 2
        152 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1270 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0149_2276 :
    rowColumnCheck integerGrams directData pair0149 2276 = true := by
  apply row_decoded_column integerGrams directData pair0149 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0149 pair2276
      2 18 65 66 0
      0 0 0 0
      pair_query0149.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0149 pair2276
        149 2276 2 1 2 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 66 18
        186 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query4440
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 65 18
        184 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query4373
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 65 66 2
        184 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1271 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 66 65 2
        186 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1272 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_0017 :
    rowColumnCheck integerGrams directData pair0150 17 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0017
    17 pair_query0017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0017
      2 19 0 17 0
      0 0 0 0
      pair_query0150.permutations pair_query0017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0017
        150 17 10 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0017
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 17 19
        136 1 10 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 0 19
        130 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 17 2
        130 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1273 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 0 2
        136 1 34 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_0082 :
    rowColumnCheck integerGrams directData pair0150 82 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0082
    82 pair_query0082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0082
      2 19 1 16 0
      0 0 0 0
      pair_query0150.permutations pair_query0082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0082
        150 82 10 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0082
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 16 19
        128 1 20 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 1 19
        138 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 16 2
        138 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 1 2
        128 1 14 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_0150 :
    rowColumnCheck integerGrams directData pair0150 150 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0150
    150 pair_query0150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0150
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0150
      2 19 2 19 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0150.permutations pair_query0150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0150
        150 150 10 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0150
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 19 19
        0 0 2 19 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 2 19
        10 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 19 2
        10 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 2 2
        0 0 19 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1275 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0150_0213 :
    rowColumnCheck integerGrams directData pair0150 213 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0213
    213 pair_query0213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0213
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0213
      2 19 3 18 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0150.permutations pair_query0213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0213
        150 213 10 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0213
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 18 19
        8 1 20 24 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 3 19
        2 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 18 2
        2 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 3 2
        8 1 34 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1291 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0150_0340 :
    rowColumnCheck integerGrams directData pair0150 340 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0340
    340 pair_query0340.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0340
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0340
      2 19 5 20 0
      0 0 0 0
      pair_query0150.permutations pair_query0340.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0340
        150 340 10 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0340
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 20 19
        132 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 5 19
        142 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 20 2
        142 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1278 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 5 2
        132 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_0579 :
    rowColumnCheck integerGrams directData pair0150 579 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0579
    579 pair_query0579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0579
      2 19 9 21 0
      0 0 0 0
      pair_query0150.permutations pair_query0579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0579
        150 579 10 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0579
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 21 19
        196 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 9 19
        206 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 21 2
        206 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 9 2
        196 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_0802 :
    rowColumnCheck integerGrams directData pair0150 802 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair0802
    802 pair_query0802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair0802
      2 19 13 22 0
      0 0 0 0
      pair_query0150.permutations pair_query0802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair0802
        150 802 10 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0802
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 22 19
        192 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 13 19
        202 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 22 2
        202 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1286 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 13 2
        192 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_1296 :
    rowColumnCheck integerGrams directData pair0150 1296 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair1296
    1296 pair_query1296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1296
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair1296
      2 19 23 31 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0150.permutations pair_query1296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair1296
        150 1296 10 2 8 10 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1296
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 31 19
        170 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 23 19
        160 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 31 2
        160 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 23 2
        170 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0150_1338 :
    rowColumnCheck integerGrams directData pair0150 1338 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair1338
    1338 pair_query1338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1338
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair1338
      2 19 24 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0150.permutations pair_query1338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair1338
        150 1338 10 2 8 11 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1338
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 30 19
        162 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0158 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 24 19
        168 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0164 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 30 2
        168 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 24 2
        162 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1303 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0150_1383 :
    rowColumnCheck integerGrams directData pair0150 1383 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair1383
    1383 pair_query1383.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1383
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair1383
      2 19 25 33 0
      0 0 0 0
      pair_query0150.permutations pair_query1383.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair1383
        150 1383 10 2 8 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1383
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 33 19
        34 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 25 19
        40 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 33 2
        40 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 25 2
        34 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0150_1423 :
    rowColumnCheck integerGrams directData pair0150 1423 = true := by
  apply row_decoded_column integerGrams directData pair0150 pair1423
    1423 pair_query1423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1423
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0150 pair1423
      2 19 26 32 0
      0 0 0 0
      pair_query0150.permutations pair_query1423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0150 pair1423
        150 1423 10 2 8 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1423
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 32 19
        42 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 26 19
        32 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 32 2
        32 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 26 2
        42 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1305 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
