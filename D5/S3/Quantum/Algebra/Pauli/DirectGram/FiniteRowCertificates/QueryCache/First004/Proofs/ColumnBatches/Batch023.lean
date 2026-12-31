/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch023
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch023.coefficient_0291_0920
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0291_0920 :
    rowColumnCheck integerGrams directData pair0291 920 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0920
    920 pair_query0920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0920
      4 33 15 35 0
      0 0 0 0
      pair_query0291.permutations pair_query0920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0920
        291 920 164 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0920
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 35 33
        196 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 15 33
        96 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 35 4
        96 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2226 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 15 4
        196 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2246 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_1110 :
    rowColumnCheck integerGrams directData pair0291 1110 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair1110
    1110 pair_query1110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair1110
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair1110
      4 33 19 27 0
      0 0 0 0
      pair_query0291.permutations pair_query1110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair1110
        291 1110 164 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query1110
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 27 33
        134 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 19 33
        34 1 4 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 27 4
        34 1 33 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 19 4
        134 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_1156 :
    rowColumnCheck integerGrams directData pair0291 1156 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair1156
    1156 pair_query1156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair1156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair1156
      4 33 20 26 0
      0 0 0 0
      pair_query0291.permutations pair_query1156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair1156
        291 1156 164 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query1156
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 26 33
        2 1 4 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 20 33
        166 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1373
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 20 26 4
        166 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2231 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 20 4
        2 1 33 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_0030 :
    rowColumnCheck integerGrams directData pair0292 30 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0030
      4 34 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0292.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0030
        292 30 32 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 30 34
        4 1 10 6 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 0 34
        36 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 30 4
        36 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2278 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 0 4
        4 1 16 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2308 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0640 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0292_0097 :
    rowColumnCheck integerGrams directData pair0292 97 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0097
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0097
      4 34 1 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0097
        292 97 32 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 31 34
        12 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query2111
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 1 34
        44 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0101
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 1 31 4
        44 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2279 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 31 1 4
        12 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2309 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_0163 :
    rowColumnCheck integerGrams directData pair0292 163 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0163
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0163
      4 34 2 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0163
        292 163 32 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 32 34
        140 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query2178
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 2 34
        172 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0168
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 2 32 4
        172 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2280 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 32 2 4
        140 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2310 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_0228 :
    rowColumnCheck integerGrams directData pair0292 228 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0228
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0228
      4 34 3 33 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0228
        292 228 32 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 33 34
        132 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query2245
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 3 34
        164 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0235
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 3 33 4
        164 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2281 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 33 3 4
        132 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2311 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_0292 :
    rowColumnCheck integerGrams directData pair0292 292 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0292
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0292
      4 34 4 34 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0292.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0292
        292 292 32 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 34 34
        0 0 4 34 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 4 34
        32 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 34 4
        32 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 4 4
        0 0 34 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2312 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2282 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0292_0535 :
    rowColumnCheck integerGrams directData pair0292 535 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0535
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0535
      4 34 8 35 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0292.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0535
        292 535 32 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 35 34
        64 1 30 26 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 8 34
        96 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 35 4
        96 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2286 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 8 4
        64 1 36 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2313 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1460 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0292_0762 :
    rowColumnCheck integerGrams directData pair0292 762 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0762
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0762
      4 34 12 36 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0292.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0762
        292 762 32 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 36 34
        68 1 20 36 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 12 34
        100 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 36 4
        100 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2290 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 12 4
        68 1 26 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2314 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1070 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0292_0959 :
    rowColumnCheck integerGrams directData pair0292 959 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0959
      4 34 16 23 0
      0 0 0 0
      pair_query0292.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0959
        292 959 32 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 23 34
        6 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 16 34
        38 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 23 4
        38 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 16 4
        6 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2301 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1010 :
    rowColumnCheck integerGrams directData pair0292 1010 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1010
      4 34 17 24 0
      0 0 0 0
      pair_query0292.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1010
        292 1010 32 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 24 34
        14 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 17 34
        46 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query1173
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 17 24 4
        46 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2295 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 17 4
        14 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2302 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1060 :
    rowColumnCheck integerGrams directData pair0292 1060 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1060
      4 34 18 25 0
      0 0 0 0
      pair_query0292.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1060
        292 1060 32 1 4 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 25 34
        142 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 18 34
        174 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query1240
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 18 25 4
        174 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2296 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 18 4
        142 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2303 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1109 :
    rowColumnCheck integerGrams directData pair0292 1109 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1109
      4 34 19 26 0
      0 0 0 0
      pair_query0292.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1109
        292 1109 32 1 4 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 26 34
        134 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 19 34
        166 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1307
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 19 26 4
        166 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2297 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 19 4
        134 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1157 :
    rowColumnCheck integerGrams directData pair0292 1157 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1157
      4 34 20 27 0
      0 0 0 0
      pair_query0292.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1157
        292 1157 32 1 4 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 27 34
        2 1 4 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 20 34
        34 1 4 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 27 4
        34 1 34 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2298 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 20 4
        2 1 34 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1204 :
    rowColumnCheck integerGrams directData pair0292 1204 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1204
      4 34 21 28 0
      0 0 0 0
      pair_query0292.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1204
        292 1204 32 1 4 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 28 34
        66 2 9 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 21 34
        98 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 28 4
        98 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2299 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 21 4
        66 2 27 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2306 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1250 :
    rowColumnCheck integerGrams directData pair0292 1250 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1250
      4 34 22 29 0
      0 0 0 0
      pair_query0292.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1250
        292 1250 32 1 4 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 29 34
        70 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query1977
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 22 34
        102 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 29 4
        102 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2300 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 29 22 4
        70 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2307 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1822 :
    rowColumnCheck integerGrams directData pair0292 1822 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1822
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1822
      4 34 37 46 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1822
        292 1822 32 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 46 34
        5 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3116
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 37 34
        37 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2513
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 37 46 4
        37 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2315 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 46 37 4
        5 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2324 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_2003 :
    rowColumnCheck integerGrams directData pair0292 2003 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair2003
      4 34 44 45 0
      0 0 0 0
      pair_query0292.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair2003
        292 2003 32 1 4 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 45 34
        7 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 44 34
        39 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2982
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 44 45 4
        39 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2322 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 44 4
        7 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2323 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
