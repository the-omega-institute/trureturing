/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch018
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch018.coefficient_1599_1482
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1599_1482 :
    rowColumnCheck integerGrams directData pair1599 1482 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair1482
    1482 pair_query1482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair1482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair1482
      30 54 27 51 0
      0 0 0 0
      pair_query1599.permutations pair_query1482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair1482
        1599 1482 51 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query1482
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 51 54
        6 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 27 54
        53 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2061 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 51 30
        53 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 27 30
        6 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1599_1522 :
    rowColumnCheck integerGrams directData pair1599 1522 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair1522
    1522 pair_query1522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair1522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair1522
      30 54 28 52 0
      0 0 0 0
      pair_query1599.permutations pair_query1522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair1522
        1599 1522 51 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query1522
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 52 54
        70 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 28 54
        117 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 52 30
        117 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3646 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 28 30
        70 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3670 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1599_1561 :
    rowColumnCheck integerGrams directData pair1599 1561 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair1561
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair1561
      30 54 29 53 0
      0 0 0 0
      pair_query1599.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair1561
        1599 1561 51 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 53 54
        66 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 53 29 54
        113 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2063 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 53 30
        113 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3647 ordered_query3581
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 29 30
        66 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3671 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1599_1599 :
    rowColumnCheck integerGrams directData pair1599 1599 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair1599
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair1599
      30 54 30 54 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1599.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair1599
        1599 1599 51 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 54 54
        0 0 30 54 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 30 54
        51 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 54 30
        51 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 30 30
        0 0 54 30 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3648 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1599_1841 :
    rowColumnCheck integerGrams directData pair1599 1841 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair1841
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair1841
      30 54 37 65 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1599.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair1841
        1599 1841 51 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 65 54
        33 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2047 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 37 54
        18 2 9 24 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2075 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 65 30
        18 2 21 18 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3655 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 37 30
        33 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1599_2024 :
    rowColumnCheck integerGrams directData pair1599 2024 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair2024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair2024
      30 54 44 66 0
      0 0 0 0
      pair_query1599.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair2024
        1599 2024 51 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 66 54
        35 2 9 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2054 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 44 54
        16 1 9 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 66 30
        16 1 27 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 44 30
        35 2 22 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1599_2037 :
    rowColumnCheck integerGrams directData pair1599 2037 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair2037
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair2037
      30 54 45 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query1599.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair2037
        1599 2037 51 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 57 54
        3 2 9 24 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 45 54
        48 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2067 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 57 30
        48 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 45 30
        3 2 21 18 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_1599_2065 :
    rowColumnCheck integerGrams directData pair1599 2065 = true := by
  apply row_decoded_column integerGrams directData pair1599 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1599 pair2065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1599 pair2065
      30 54 46 64 0
      0 0 0 0
      pair_query1599.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1599 pair2065
        1599 2065 51 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1599 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 64 54
        1 1 9 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 46 54
        50 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 64 30
        50 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 46 30
        1 1 27 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_0054 :
    rowColumnCheck integerGrams directData pair1600 54 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair0054
    54 pair_query0054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair0054
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair0054
      30 55 0 54 0
      0 0 0 0
      pair_query1600.permutations pair_query0054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair0054
        1600 54 19 2 9 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query0054
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 54 55
        32 1 10 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 0 55
        51 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 54 30
        51 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 0 30
        32 1 28 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_0983 :
    rowColumnCheck integerGrams directData pair1600 983 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair0983
    983 pair_query0983.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair0983
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair0983
      30 55 16 47 0
      0 0 0 0
      pair_query1600.permutations pair_query0983.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair0983
        1600 983 19 2 9 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query0983
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 47 55
        34 1 30 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 16 55
        49 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2057 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 47 30
        49 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 16 30
        34 1 18 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1034 :
    rowColumnCheck integerGrams directData pair1600 1034 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1034
    1034 pair_query1034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1034
      30 55 17 48 0
      0 0 0 0
      pair_query1600.permutations pair_query1034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1034
        1600 1034 19 2 9 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1034
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 48 55
        42 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 48 17 55
        57 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2058 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 48 30
        57 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3702 ordered_query3246
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 17 30
        42 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3733 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1084 :
    rowColumnCheck integerGrams directData pair1600 1084 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1084
    1084 pair_query1084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1084
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1084
      30 55 18 49 0
      0 0 0 0
      pair_query1600.permutations pair_query1084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1084
        1600 1084 19 2 9 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1084
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 49 55
        170 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 49 18 55
        185 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2059 ordered_query1261
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 18 49 30
        185 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3703 ordered_query3313
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 18 30
        170 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1133 :
    rowColumnCheck integerGrams directData pair1600 1133 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1133
    1133 pair_query1133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1133
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1133
      30 55 19 50 0
      0 0 0 0
      pair_query1600.permutations pair_query1133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1133
        1600 1133 19 2 9 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1133
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 50 55
        162 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2029 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 50 19 55
        177 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2060 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 50 30
        177 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3704 ordered_query3380
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 19 30
        162 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3735 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1181 :
    rowColumnCheck integerGrams directData pair1600 1181 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1181
    1181 pair_query1181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1181
      30 55 20 51 0
      0 0 0 0
      pair_query1600.permutations pair_query1181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1181
        1600 1181 19 2 9 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1181
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 51 55
        38 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 20 55
        53 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2061 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 51 30
        53 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3705 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 20 30
        38 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1228 :
    rowColumnCheck integerGrams directData pair1600 1228 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1228
    1228 pair_query1228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1228
      30 55 21 52 0
      0 0 0 0
      pair_query1600.permutations pair_query1228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1228
        1600 1228 19 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1228
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 52 55
        102 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 21 55
        117 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query1462
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 21 52 30
        117 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3706 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 21 30
        102 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3737 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1274 :
    rowColumnCheck integerGrams directData pair1600 1274 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1274
    1274 pair_query1274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1274
      30 55 22 53 0
      0 0 0 0
      pair_query1600.permutations pair_query1274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1274
        1600 1274 19 2 9 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1274
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 53 55
        98 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 53 22 55
        113 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2063 ordered_query1529
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 22 53 30
        113 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3707 ordered_query3581
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 22 30
        98 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3738 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1600_1321 :
    rowColumnCheck integerGrams directData pair1600 1321 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1321
    1321 pair_query1321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1321
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1321
      30 55 23 56 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1600.permutations pair_query1321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1321
        1600 1321 19 2 9 8 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1321
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 56 55
        2 1 30 38 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 23 55
        17 1 9 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 56 30
        17 1 18 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 23 30
        2 1 28 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3741 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1600_1600 :
    rowColumnCheck integerGrams directData pair1600 1600 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1600
    1600 pair_query1600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1600
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1600
      30 55 30 55 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1600.permutations pair_query1600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1600
        1600 1600 19 2 9 9 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1600
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 55 55
        0 0 30 55 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 55 30 55
        19 2 9 9 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2065 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 55 30
        19 2 18 18 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query3715
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 30 30
        0 0 55 30 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3715 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1600_1840 :
    rowColumnCheck integerGrams directData pair1600 1840 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair1840
    1840 pair_query1840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair1840
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair1840
      30 55 37 64 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1600.permutations pair_query1840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair1840
        1600 1840 19 2 9 10 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query1840
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 64 55
        33 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 37 55
        50 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 64 30
        50 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 37 30
        33 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1600_2015 :
    rowColumnCheck integerGrams directData pair1600 2015 = true := by
  apply row_decoded_column integerGrams directData pair1600 pair2015
    2015 pair_query2015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1600 pair2015
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1600 pair2015
      30 55 44 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query1600.permutations pair_query2015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1600 pair2015
        1600 2015 19 2 9 11 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1600 pair_query2015
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 57 55
        35 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2054 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 44 55
        48 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2067 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 57 30
        48 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 44 30
        35 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3742 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
