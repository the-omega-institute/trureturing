/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch003.coefficient_1576_2243
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1576_2243 :
    rowColumnCheck integerGrams directData pair1576 2243 = true := by
  apply row_decoded_column integerGrams directData pair1576 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1576 pair2243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1576 pair2243
      30 31 59 60 0
      0 0 0 0
      pair_query1576.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1576 pair2243
        1576 2243 8 1 6 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1576 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 59 60 31
        184 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2069 ordered_query4051
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 60 59 31
        176 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2070 ordered_query3984
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 59 60 30
        176 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2136 ordered_query4050
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 60 59 30
        184 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2137 ordered_query3983
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_0002 :
    rowColumnCheck integerGrams directData pair1577 2 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0002
      30 32 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1577.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0002
        1577 2 136 1 6 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 2 32
        32 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query2010 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 0 32
        168 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2012 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 2 30
        168 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2144 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 0 30
        32 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2146 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1577_0069 :
    rowColumnCheck integerGrams directData pair1577 69 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0069
      30 32 1 3 0
      0 0 0 0
      pair_query1577.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0069
        1577 69 136 1 6 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 3 32
        40 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 1 32
        160 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2013 ordered_query0099
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 1 3 30
        160 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2145 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 1 30
        40 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2147 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_0264 :
    rowColumnCheck integerGrams directData pair1577 264 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0264
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0264
      30 32 4 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1577.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0264
        1577 264 136 1 6 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 6 32
        36 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 4 32
        172 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2016 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 6 30
        172 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 4 30
        36 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2150 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1577_0327 :
    rowColumnCheck integerGrams directData pair1577 327 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0327
      30 32 5 7 0
      0 0 0 0
      pair_query1577.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0327
        1577 327 136 1 6 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 7 32
        44 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2015 ordered_query0501
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 5 32
        164 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2017 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 7 30
        164 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2149 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 7 5 30
        44 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2151 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_0510 :
    rowColumnCheck integerGrams directData pair1577 510 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0510
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0510
      30 32 8 10 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1577.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0510
        1577 510 136 1 6 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 10 32
        100 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query0702
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 8 32
        236 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2020 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 10 30
        236 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 10 8 30
        100 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2154 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1577_0569 :
    rowColumnCheck integerGrams directData pair1577 569 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0569
      30 32 9 11 0
      0 0 0 0
      pair_query1577.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0569
        1577 569 136 1 6 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 11 32
        108 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2019 ordered_query0769
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 11 9 32
        228 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2021 ordered_query0635
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 9 11 30
        228 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2153 ordered_query0767
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 11 9 30
        108 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2155 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_0740 :
    rowColumnCheck integerGrams directData pair1577 740 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0740
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0740
      30 32 12 14 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1577.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0740
        1577 740 136 1 6 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 14 32
        96 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query0970
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 12 32
        232 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 14 30
        232 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2156 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 14 12 30
        96 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2158 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1577_0795 :
    rowColumnCheck integerGrams directData pair1577 795 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0795
      30 32 13 15 0
      0 0 0 0
      pair_query1577.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0795
        1577 795 136 1 6 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 13 15 32
        104 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2023 ordered_query1037
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 15 13 32
        224 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2025 ordered_query0903
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 13 15 30
        224 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2157 ordered_query1035
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 15 13 30
        104 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2159 ordered_query0901
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_0954 :
    rowColumnCheck integerGrams directData pair1577 954 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0954
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair0954
      30 32 16 18 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1577.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair0954
        1577 954 136 1 6 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 18 32
        34 1 30 22 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 16 32
        170 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2028 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 18 30
        170 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2160 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 16 30
        34 1 32 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1577_1005 :
    rowColumnCheck integerGrams directData pair1577 1005 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1005
      30 32 17 19 0
      0 0 0 0
      pair_query1577.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1005
        1577 1005 136 1 6 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 19 32
        42 2 24 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 17 32
        162 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2029 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 19 30
        162 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 17 30
        42 2 26 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_1290 :
    rowColumnCheck integerGrams directData pair1577 1290 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1290
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1290
      30 32 23 25 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1577.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1290
        1577 1290 136 1 6 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 25 32
        2 1 30 22 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 23 32
        138 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2035 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 25 30
        138 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2167 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 23 30
        2 1 32 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1577_1334 :
    rowColumnCheck integerGrams directData pair1577 1334 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1334
      30 32 24 26 0
      0 0 0 0
      pair_query1577.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1334
        1577 1334 136 1 6 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 26 32
        10 2 24 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 24 32
        130 2 24 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 26 30
        130 2 26 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2168 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 24 30
        10 2 26 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_1577 :
    rowColumnCheck integerGrams directData pair1577 1577 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1577
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1577
      30 32 30 32 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1577.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1577
        1577 1577 136 1 6 6 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 32 32
        0 0 30 32 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 30 32
        136 1 6 6 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 32 30
        136 1 16 16 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 30 30
        0 0 32 30 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2176 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2174 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1577_1614 :
    rowColumnCheck integerGrams directData pair1577 1614 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1614
      30 32 31 33 0
      0 0 0 0
      pair_query1577.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1614
        1577 1614 136 1 6 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 33 32
        8 1 6 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 31 32
        128 1 6 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 33 30
        128 1 26 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 31 30
        8 1 26 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1056 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_1815 :
    rowColumnCheck integerGrams directData pair1577 1815 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1815
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1815
      30 32 37 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1577.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1815
        1577 1815 136 1 6 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 39 32
        33 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query2645
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 39 37 32
        169 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2049 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 39 30
        169 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2181 ordered_query2643
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 39 37 30
        33 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2183 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1577_1845 :
    rowColumnCheck integerGrams directData pair1577 1845 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair1845
      30 32 38 40 0
      0 0 0 0
      pair_query1577.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair1845
        1577 1845 136 1 6 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 38 40 32
        41 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2048 ordered_query2712
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 40 38 32
        161 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2050 ordered_query2578
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 38 40 30
        161 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2182 ordered_query2710
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 40 38 30
        41 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2184 ordered_query2576
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_2070 :
    rowColumnCheck integerGrams directData pair1577 2070 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2070
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair2070
      30 32 47 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1577.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair2070
        1577 2070 136 1 6 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 49 32
        49 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2057 ordered_query3315
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 49 47 32
        185 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2059 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 49 30
        185 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3313
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 49 47 30
        49 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2193 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1577_2090 :
    rowColumnCheck integerGrams directData pair1577 2090 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair2090
      30 32 48 50 0
      0 0 0 0
      pair_query1577.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair2090
        1577 2090 136 1 6 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 48 50 32
        57 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2058 ordered_query3382
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 50 48 32
        177 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2060 ordered_query3248
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 48 50 30
        177 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2192 ordered_query3380
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 50 48 30
        57 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2194 ordered_query3246
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1577_2225 :
    rowColumnCheck integerGrams directData pair1577 2225 = true := by
  apply row_decoded_column integerGrams directData pair1577 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2225
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1577 pair2225
      30 32 57 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1577.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1577 pair2225
        1577 2225 136 1 6 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 59 32
        48 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2067 ordered_query3985
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 59 57 32
        184 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2069 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 59 30
        184 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2201 ordered_query3983
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 59 57 30
        48 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2203 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
