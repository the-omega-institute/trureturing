/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch011.coefficient_0520_1538
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0520_1538 :
    rowColumnCheck integerGrams directData pair0520 1538 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1538
    1538 pair_query1538.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1538
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1538
      8 20 29 30 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0520.permutations pair_query1538.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1538
        520 1538 66 2 8 11 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1538
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 30 20
        38 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 29 20
        100 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 30 8
        100 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 29 8
        38 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0520_1979 :
    rowColumnCheck integerGrams directData pair0520 1979 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1979
    1979 pair_query1979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1979
      8 20 43 44 0
      0 0 0 0
      pair_query0520.permutations pair_query1979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1979
        520 1979 66 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1979
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 44 20
        5 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 43 20
        71 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 44 8
        71 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 43 8
        5 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_2174 :
    rowColumnCheck integerGrams directData pair0520 2174 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair2174
    2174 pair_query2174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair2174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair2174
      8 20 53 54 0
      0 0 0 0
      pair_query0520.permutations pair_query2174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair2174
        520 2174 66 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query2174
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 54 20
        21 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 53 20
        87 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 54 8
        87 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 53 8
        21 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_2269 :
    rowColumnCheck integerGrams directData pair0520 2269 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair2269
    2269 pair_query2269.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair2269
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair2269
      8 20 63 64 0
      0 0 0 0
      pair_query0520.permutations pair_query2269.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair2269
        520 2269 66 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query2269
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 64 20
        20 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 63 20
        86 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 64 8
        86 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 63 8
        20 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_0016 :
    rowColumnCheck integerGrams directData pair0521 16 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0016
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0016
      8 21 0 16 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0521.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0016
        521 16 2 1 5 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 16 21
        68 1 10 4 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 0 21
        70 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 16 8
        70 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 0 8
        68 1 14 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0560 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0521_0083 :
    rowColumnCheck integerGrams directData pair0521 83 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0083
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0083
      8 21 1 17 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0083
        521 83 2 1 5 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 17 21
        76 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 1 21
        78 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 17 8
        78 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 1 8
        76 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_0149 :
    rowColumnCheck integerGrams directData pair0521 149 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0149
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0149
      8 21 2 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0149
        521 149 2 1 5 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 18 21
        204 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 2 21
        206 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 18 8
        206 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 2 8
        204 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_0214 :
    rowColumnCheck integerGrams directData pair0521 214 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0214
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0214
      8 21 3 19 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0214
        521 214 2 1 5 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 19 21
        196 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 3 21
        198 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 19 8
        198 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 3 8
        196 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_0278 :
    rowColumnCheck integerGrams directData pair0521 278 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0278
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0278
      8 21 4 20 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0521.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0278
        521 278 2 1 5 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 20 21
        64 1 20 34 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 4 21
        66 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 20 8
        66 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 4 8
        64 1 24 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0521_0521 :
    rowColumnCheck integerGrams directData pair0521 521 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0521
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0521
      8 21 8 21 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0521.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0521
        521 521 2 1 5 5 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 21 21
        0 0 8 21 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 8 21
        2 1 5 5 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 21 8
        2 1 15 15 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 8 8
        0 0 21 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1415 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0521_0748 :
    rowColumnCheck integerGrams directData pair0521 748 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0748
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0748
      8 21 12 22 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0521.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0748
        521 748 2 1 5 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 22 21
        4 1 20 34 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 12 21
        6 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 22 8
        6 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 12 8
        4 1 24 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0521_1295 :
    rowColumnCheck integerGrams directData pair0521 1295 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1295
      8 21 23 30 0
      0 0 0 0
      pair_query0521.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1295
        521 1295 2 1 5 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 30 21
        102 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 23 21
        100 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 30 8
        100 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 23 8
        102 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1339 :
    rowColumnCheck integerGrams directData pair0521 1339 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1339
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1339
      8 21 24 31 0
      0 0 0 0
      pair_query0521.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1339
        521 1339 2 1 5 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 31 21
        110 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 24 21
        108 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 31 8
        108 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 24 8
        110 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1382 :
    rowColumnCheck integerGrams directData pair0521 1382 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1382
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1382
      8 21 25 32 0
      0 0 0 0
      pair_query0521.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1382
        521 1382 2 1 5 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 32 21
        238 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 25 21
        236 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 32 8
        236 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 25 8
        238 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1424 :
    rowColumnCheck integerGrams directData pair0521 1424 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1424
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1424
      8 21 26 33 0
      0 0 0 0
      pair_query0521.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1424
        521 1424 2 1 5 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 33 21
        230 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 26 21
        228 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 33 8
        228 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 26 8
        230 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1465 :
    rowColumnCheck integerGrams directData pair0521 1465 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1465
      8 21 27 34 0
      0 0 0 0
      pair_query0521.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1465
        521 1465 2 1 5 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 34 21
        98 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 27 21
        96 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 34 8
        96 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 27 8
        98 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1505 :
    rowColumnCheck integerGrams directData pair0521 1505 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1505
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1505
      8 21 28 35 0
      0 0 0 0
      pair_query0521.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1505
        521 1505 2 1 5 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 35 21
        34 1 5 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 28 21
        32 1 5 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 35 8
        32 1 35 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 28 8
        34 1 25 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1544 :
    rowColumnCheck integerGrams directData pair0521 1544 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1544
      8 21 29 36 0
      0 0 0 0
      pair_query0521.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1544
        521 1544 2 1 5 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 36 21
        38 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 29 21
        36 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 36 8
        36 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 29 8
        38 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1820 :
    rowColumnCheck integerGrams directData pair0521 1820 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1820
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1820
      8 21 37 44 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1820
        521 1820 2 1 5 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 44 21
        69 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 37 21
        71 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 44 8
        71 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 37 8
        69 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
