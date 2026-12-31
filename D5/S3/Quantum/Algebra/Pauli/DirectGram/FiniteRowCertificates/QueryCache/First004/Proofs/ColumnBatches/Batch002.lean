/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch002.coefficient_0262_2275
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0262_2275 :
    rowColumnCheck integerGrams directData pair0262 2275 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair2275
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair2275
      4 4 65 65 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0262.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair2275
        262 2275 0 0 4 65 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 65 4
        54 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0333 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0262_2277 :
    rowColumnCheck integerGrams directData pair0262 2277 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair2277
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair2277
      4 4 66 66 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0262.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair2277
        262 2277 0 0 4 66 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 66 4
        52 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0334 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0263_0001 :
    rowColumnCheck integerGrams directData pair0263 1 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0001
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0001
      4 5 0 1 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0263.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0001
        263 1 8 1 1 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 1 5
        4 1 10 1 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 0 5
        12 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0269 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 1 4
        12 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 0 4
        4 1 11 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0440 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0263_0134 :
    rowColumnCheck integerGrams directData pair0263 134 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0134
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0134
      4 5 2 3 0
      0 0 0 0
      pair_query0263.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0134
        263 134 8 1 1 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 3 5
        140 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 2 5
        132 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 3 4
        132 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 2 4
        140 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_0263 :
    rowColumnCheck integerGrams directData pair0263 263 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0263
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0263
      4 5 4 5 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0263.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0263
        263 263 8 1 1 1 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 5 5
        0 0 4 5 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 4 5
        8 1 1 1 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 5 4
        8 1 11 11 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 4 4
        0 0 5 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0339 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0263_0388 :
    rowColumnCheck integerGrams directData pair0263 388 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0388
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0388
      4 5 6 7 0
      0 0 0 0
      pair_query0263.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0388
        263 388 8 1 1 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 7 5
        136 1 1 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 6 5
        128 1 1 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 7 4
        128 1 31 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 6 4
        136 1 21 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0851 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_0509 :
    rowColumnCheck integerGrams directData pair0263 509 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0509
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0509
      4 5 8 9 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0263.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0509
        263 509 8 1 1 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 9 5
        64 1 30 21 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 8 5
        72 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0277 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 9 4
        72 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 8 4
        64 1 31 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1260 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0263_0626 :
    rowColumnCheck integerGrams directData pair0263 626 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0626
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0626
      4 5 10 11 0
      0 0 0 0
      pair_query0263.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0626
        263 626 8 1 1 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 11 5
        200 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 10 5
        192 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 11 4
        192 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 10 4
        200 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_0739 :
    rowColumnCheck integerGrams directData pair0263 739 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0739
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0739
      4 5 12 13 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0263.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0739
        263 739 8 1 1 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 13 5
        68 1 20 31 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 12 5
        76 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0281 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 13 4
        76 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 12 4
        68 1 21 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0870 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0263_0848 :
    rowColumnCheck integerGrams directData pair0263 848 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0848
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0848
      4 5 14 15 0
      0 0 0 0
      pair_query0263.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0848
        263 848 8 1 1 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 15 5
        204 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 14 5
        196 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 15 4
        196 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 14 4
        204 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_0953 :
    rowColumnCheck integerGrams directData pair0263 953 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair0953
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair0953
      4 5 16 17 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0263.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair0953
        263 953 8 1 1 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 17 5
        6 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 16 5
        14 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 17 4
        14 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 16 4
        6 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0263_1054 :
    rowColumnCheck integerGrams directData pair0263 1054 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1054
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1054
      4 5 18 19 0
      0 0 0 0
      pair_query0263.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1054
        263 1054 8 1 1 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 19 5
        142 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 18 5
        134 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 19 4
        134 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 18 4
        142 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_1289 :
    rowColumnCheck integerGrams directData pair0263 1289 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1289
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1289
      4 5 23 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0263.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1289
        263 1289 8 1 1 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 24 5
        38 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 23 5
        46 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 24 4
        46 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 23 4
        38 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0263_1376 :
    rowColumnCheck integerGrams directData pair0263 1376 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1376
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1376
      4 5 25 26 0
      0 0 0 0
      pair_query0263.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1376
        263 1376 8 1 1 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 26 5
        174 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 25 5
        166 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 26 4
        166 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 25 4
        174 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_1576 :
    rowColumnCheck integerGrams directData pair0263 1576 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1576
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1576
      4 5 30 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0263.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1576
        263 1576 8 1 1 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 31 5
        36 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 30 5
        44 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 31 4
        44 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 30 4
        36 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0263_1649 :
    rowColumnCheck integerGrams directData pair0263 1649 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1649
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1649
      4 5 32 33 0
      0 0 0 0
      pair_query0263.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1649
        263 1649 8 1 1 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 33 5
        172 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 32 5
        164 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 33 4
        164 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 32 4
        172 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0368 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_1814 :
    rowColumnCheck integerGrams directData pair0263 1814 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1814
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1814
      4 5 37 38 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0263.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1814
        263 1814 8 1 1 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 38 5
        5 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 37 5
        13 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 38 4
        13 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0372 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 37 4
        5 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0263_1873 :
    rowColumnCheck integerGrams directData pair0263 1873 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair1873
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair1873
      4 5 39 40 0
      0 0 0 0
      pair_query0263.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair1873
        263 1873 8 1 1 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 40 5
        141 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query2685
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 39 5
        133 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query2618
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 39 40 4
        133 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0374 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 40 39 4
        141 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0375 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0263_2069 :
    rowColumnCheck integerGrams directData pair0263 2069 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair2069
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair2069
      4 5 47 48 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0263.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair2069
        263 2069 8 1 1 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 48 5
        21 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 47 5
        29 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 48 4
        29 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 47 4
        21 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0263_2108 :
    rowColumnCheck integerGrams directData pair0263 2108 = true := by
  apply row_decoded_column integerGrams directData pair0263 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0263 pair2108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0263 pair2108
      4 5 49 50 0
      0 0 0 0
      pair_query0263.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0263 pair2108
        263 2108 8 1 1 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0263 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 50 5
        157 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 49 5
        149 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 50 4
        149 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 49 4
        157 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
