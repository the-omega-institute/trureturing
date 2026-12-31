/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch017.coefficient_1830_1610
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1830_1610 :
    rowColumnCheck integerGrams directData pair1830 1610 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1610
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1610
      37 54 30 65 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1830.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1610
        1830 1610 18 2 11 9 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 65 54
        33 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2509 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 30 54
        51 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2544 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 65 37
        51 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3648 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 30 37
        33 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1830_1830 :
    rowColumnCheck integerGrams directData pair1830 1830 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1830
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1830
      37 54 37 54 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1830.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1830
        1830 1830 18 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 54 54
        0 0 37 54 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 37 54
        18 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 54 37
        18 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 37 37
        0 0 54 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3655 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1830_2005 :
    rowColumnCheck integerGrams directData pair1830 2005 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair2005
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair2005
      37 54 44 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1830.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair2005
        1830 2005 18 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 47 54
        2 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 44 54
        16 1 30 37 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 47 37
        16 1 27 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 44 37
        2 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1830_2036 :
    rowColumnCheck integerGrams directData pair1830 2036 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair2036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair2036
      37 54 45 56 0
      0 0 0 0
      pair_query1830.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair2036
        1830 2036 18 2 11 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 56 54
        34 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 45 54
        48 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 56 37
        48 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 45 37
        34 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_2056 :
    rowColumnCheck integerGrams directData pair1830 2056 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair2056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair2056
      37 54 46 55 0
      0 0 0 0
      pair_query1830.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair2056
        1830 2056 18 2 11 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 55 54
        32 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 46 54
        50 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 55 37
        50 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 46 37
        32 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_0065 :
    rowColumnCheck integerGrams directData pair1831 65 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair0065
    65 pair_query0065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair0065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair0065
      37 55 0 65 0
      0 0 0 0
      pair_query1831.permutations pair_query0065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair0065
        1831 65 50 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query0065
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 65 55
        1 1 10 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 0 55
        51 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 65 37
        51 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 0 37
        1 1 28 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1002 :
    rowColumnCheck integerGrams directData pair1831 1002 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1002
    1002 pair_query1002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1002
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1002
      37 55 16 66 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1831.permutations pair_query1002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1002
        1831 1002 50 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1002
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 66 55
        3 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2495 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 16 55
        49 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2545 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 66 37
        49 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3701 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 16 37
        3 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1831_1322 :
    rowColumnCheck integerGrams directData pair1831 1322 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1322
    1322 pair_query1322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1322
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1322
      37 55 23 57 0
      0 0 0 0
      pair_query1831.permutations pair_query1322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1322
        1831 1322 50 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1322
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 57 55
        35 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 23 55
        17 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 57 37
        17 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 23 37
        35 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1366 :
    rowColumnCheck integerGrams directData pair1831 1366 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1366
    1366 pair_query1366.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1366
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1366
      37 55 24 58 0
      0 0 0 0
      pair_query1831.permutations pair_query1366.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1366
        1831 1366 50 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1366
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 58 55
        43 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query3941
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 24 55
        25 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 58 37
        25 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 58 24 37
        43 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3743 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1409 :
    rowColumnCheck integerGrams directData pair1831 1409 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1409
    1409 pair_query1409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1409
      37 55 25 59 0
      0 0 0 0
      pair_query1831.permutations pair_query1409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1409
        1831 1409 50 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1409
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 59 55
        171 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 25 55
        153 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 59 37
        153 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 25 37
        171 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3744 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1451 :
    rowColumnCheck integerGrams directData pair1831 1451 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1451
    1451 pair_query1451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1451
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1451
      37 55 26 60 0
      0 0 0 0
      pair_query1831.permutations pair_query1451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1451
        1831 1451 50 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1451
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 60 55
        163 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 26 55
        145 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 60 37
        145 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 26 37
        163 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1492 :
    rowColumnCheck integerGrams directData pair1831 1492 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1492
    1492 pair_query1492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1492
      37 55 27 61 0
      0 0 0 0
      pair_query1831.permutations pair_query1492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1492
        1831 1492 50 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1492
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 61 55
        39 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 27 55
        21 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 61 37
        21 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 27 37
        39 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1532 :
    rowColumnCheck integerGrams directData pair1831 1532 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1532
    1532 pair_query1532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1532
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1532
      37 55 28 62 0
      0 0 0 0
      pair_query1831.permutations pair_query1532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1532
        1831 1532 50 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1532
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 62 55
        103 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 28 55
        85 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 62 37
        85 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 28 37
        103 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1571 :
    rowColumnCheck integerGrams directData pair1831 1571 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1571
    1571 pair_query1571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1571
      37 55 29 63 0
      0 0 0 0
      pair_query1831.permutations pair_query1571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1571
        1831 1571 50 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1571
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 63 55
        99 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 29 55
        81 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 63 37
        81 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 29 37
        99 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3748 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1609 :
    rowColumnCheck integerGrams directData pair1831 1609 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1609
    1609 pair_query1609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1609
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1609
      37 55 30 64 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1831.permutations pair_query1609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1609
        1831 1609 50 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1609
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 64 55
        33 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 30 55
        19 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 64 37
        19 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 30 37
        33 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1831_1831 :
    rowColumnCheck integerGrams directData pair1831 1831 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1831
    1831 pair_query1831.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1831
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1831
      37 55 37 55 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1831.permutations pair_query1831.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1831
        1831 1831 50 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1831
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 55 55
        0 0 37 55 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 37 55
        50 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 55 37
        50 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 37 37
        0 0 55 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3722 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1831_2014 :
    rowColumnCheck integerGrams directData pair1831 2014 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair2014
    2014 pair_query2014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair2014
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair2014
      37 55 44 56 0
      0 0 0 0
      pair_query1831.permutations pair_query2014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair2014
        1831 2014 50 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query2014
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 56 55
        2 1 7 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 44 55
        48 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 56 37
        48 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 44 37
        2 1 28 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_2027 :
    rowColumnCheck integerGrams directData pair1831 2027 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair2027
    2027 pair_query2027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair2027
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair2027
      37 55 45 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1831.permutations pair_query2027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair2027
        1831 2027 50 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query2027
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 47 55
        34 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 45 55
        16 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 47 37
        16 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 45 37
        34 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1831_2055 :
    rowColumnCheck integerGrams directData pair1831 2055 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair2055
    2055 pair_query2055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair2055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair2055
      37 55 46 54 0
      0 0 0 0
      pair_query1831.permutations pair_query2055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair2055
        1831 2055 50 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query2055
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 54 55
        32 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 46 55
        18 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 54 37
        18 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 46 37
        32 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_0066 :
    rowColumnCheck integerGrams directData pair1832 66 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair0066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair0066
      37 56 0 66 0
      0 0 0 0
      pair_query1832.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair0066
        1832 66 48 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 66 56
        1 1 10 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 0 56
        49 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 66 37
        49 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3752 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 0 37
        1 1 29 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
