/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch013.coefficient_2080_0876
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2080_0876 :
    rowColumnCheck integerGrams directData pair2080 876 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair0876
    876 pair_query0876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair0876
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair0876
      47 59 14 43 0
      0 0 0 0
      pair_query2080.permutations pair_query0876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair0876
        2080 876 137 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query0876
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 43 59
        217 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 14 59
        80 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 43 47
        80 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3967 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 14 47
        217 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3996 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2080_1079 :
    rowColumnCheck integerGrams directData pair2080 1079 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair1079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair1079
      47 59 18 44 0
      0 0 0 0
      pair_query2080.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair1079
        2080 1079 137 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 44 59
        155 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3167 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 18 59
        18 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 44 47
        18 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 18 47
        155 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2080_1395 :
    rowColumnCheck integerGrams directData pair2080 1395 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair1395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair1395
      47 59 25 45 0
      0 0 0 0
      pair_query2080.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair1395
        2080 1395 137 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 45 59
        187 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 25 59
        50 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 45 47
        50 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 25 47
        187 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2080_1662 :
    rowColumnCheck integerGrams directData pair2080 1662 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair1662
    1662 pair_query1662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair1662
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair1662
      47 59 32 46 0
      0 0 0 0
      pair_query2080.permutations pair_query1662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair1662
        2080 1662 137 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query1662
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 46 59
        185 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 32 59
        48 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 46 47
        48 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 32 47
        185 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3999 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2080_2080 :
    rowColumnCheck integerGrams directData pair2080 2080 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair2080
    2080 pair_query2080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2080
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair2080
      47 59 47 59 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query2080.permutations pair_query2080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair2080
        2080 2080 137 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query2080
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 59 59
        0 0 47 59 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 47 59
        137 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 59 47
        137 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 47 47
        0 0 59 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4000 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_2080_2100 :
    rowColumnCheck integerGrams directData pair2080 2100 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair2100
    2100 pair_query2100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2100
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair2100
      47 59 48 60 0
      0 0 0 0
      pair_query2080.permutations pair_query2100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair2100
        2080 2100 137 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query2100
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 60 59
        8 1 8 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 48 59
        129 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 60 47
        129 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4001 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 48 47
        8 1 29 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2080_2115 :
    rowColumnCheck integerGrams directData pair2080 2115 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair2115
    2115 pair_query2115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2115
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair2115
      47 59 49 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query2080.permutations pair_query2115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair2115
        2080 2115 137 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query2115
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 57 59
        136 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 49 59
        1 1 20 22 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 57 47
        1 1 32 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 49 47
        136 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_2080_2133 :
    rowColumnCheck integerGrams directData pair2080 2133 = true := by
  apply row_decoded_column integerGrams directData pair2080 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2080 pair2133
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2080 pair2133
      47 59 50 58 0
      0 0 0 0
      pair_query2080.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2080 pair2133
        2080 2133 137 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2080 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 58 59
        128 1 8 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 50 59
        9 2 20 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 58 47
        9 2 26 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 50 47
        128 1 29 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_0040 :
    rowColumnCheck integerGrams directData pair2081 40 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0040
      47 60 0 40 0
      0 0 0 0
      pair_query2081.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0040
        2081 40 129 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 40 60
        17 1 10 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 0 60
        144 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 40 47
        144 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 0 47
        17 1 33 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_0105 :
    rowColumnCheck integerGrams directData pair2081 105 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0105
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0105
      47 60 1 39 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2081.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0105
        2081 105 129 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 39 60
        25 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 1 60
        152 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 39 47
        152 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 1 47
        25 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2081_0169 :
    rowColumnCheck integerGrams directData pair2081 169 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0169
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0169
      47 60 2 38 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query2081.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0169
        2081 169 129 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 38 60
        153 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3151 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 2 60
        24 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3187 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 38 47
        24 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4022 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 2 47
        153 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_2081_0232 :
    rowColumnCheck integerGrams directData pair2081 232 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0232
      47 60 3 37 0
      0 0 0 0
      pair_query2081.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0232
        2081 232 129 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 37 60
        145 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 3 60
        16 1 20 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0803 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 37 47
        16 1 13 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 3 47
        145 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_0482 :
    rowColumnCheck integerGrams directData pair2081 482 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0482
      47 60 7 41 0
      0 0 0 0
      pair_query2081.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0482
        2081 482 129 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 41 60
        149 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 7 60
        20 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 41 47
        20 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 7 47
        149 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4061 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_0713 :
    rowColumnCheck integerGrams directData pair2081 713 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0713
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0713
      47 60 11 42 0
      0 0 0 0
      pair_query2081.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0713
        2081 713 129 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 42 60
        213 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 11 60
        84 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 42 47
        84 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 11 47
        213 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4062 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_0928 :
    rowColumnCheck integerGrams directData pair2081 928 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair0928
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair0928
      47 60 15 43 0
      0 0 0 0
      pair_query2081.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair0928
        2081 928 129 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 43 60
        209 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query2941
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 15 60
        80 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 43 47
        80 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 43 15 47
        209 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4063 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_1127 :
    rowColumnCheck integerGrams directData pair2081 1127 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair1127
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair1127
      47 60 19 44 0
      0 0 0 0
      pair_query2081.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair1127
        2081 1127 129 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 44 60
        147 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3168 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 19 60
        18 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 44 47
        18 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 19 47
        147 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_1436 :
    rowColumnCheck integerGrams directData pair2081 1436 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair1436
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair1436
      47 60 26 45 0
      0 0 0 0
      pair_query2081.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair1436
        2081 1436 129 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 45 60
        179 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 26 60
        50 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 45 47
        50 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 26 47
        179 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_1696 :
    rowColumnCheck integerGrams directData pair2081 1696 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair1696
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair1696
      47 60 33 46 0
      0 0 0 0
      pair_query2081.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair1696
        2081 1696 129 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 46 60
        177 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 33 60
        48 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 46 47
        48 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 33 47
        177 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_2081 :
    rowColumnCheck integerGrams directData pair2081 2081 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2081
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair2081
      47 60 47 60 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query2081.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair2081
        2081 2081 129 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 60 60
        0 0 47 60 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 47 60
        129 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 60 47
        129 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 47 47
        0 0 60 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4067 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_2081_2099 :
    rowColumnCheck integerGrams directData pair2081 2099 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair2099
      47 60 48 59 0
      0 0 0 0
      pair_query2081.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair2099
        2081 2099 129 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 59 60
        8 1 8 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 48 60
        137 2 20 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 59 47
        137 2 27 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 48 47
        8 1 39 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1578 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
