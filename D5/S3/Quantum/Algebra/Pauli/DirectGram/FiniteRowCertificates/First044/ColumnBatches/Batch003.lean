/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch003.coefficient_2003_2273
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Entries044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2003_2273 :
    rowColumnCheck integerGrams directData pair2003 2273 = true := by
  apply row_decoded_column integerGrams directData pair2003 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2003 pair2273
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2003 pair2273
      44 45 64 65 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2003.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2003 pair2273
        2003 2273 32 1 17 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2003 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 65 45
        17 1 27 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 65 64 45
        49 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3013 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 65 44
        49 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query4399
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 64 44
        17 1 28 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2004_0023 :
    rowColumnCheck integerGrams directData pair2004 23 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0023
      44 46 0 23 0
      0 0 0 0
      pair_query2004.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0023
        2004 23 34 1 17 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 23 46
        3 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2948 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 23 0 46
        33 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2971 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 23 44
        33 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3082 ordered_query1585
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 0 44
        3 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0090 :
    rowColumnCheck integerGrams directData pair2004 90 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0090
      44 46 1 24 0
      0 0 0 0
      pair_query2004.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0090
        2004 90 34 1 17 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 1 24 46
        11 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2949 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 24 1 46
        41 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2972 ordered_query0113
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 1 24 44
        41 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3083 ordered_query1652
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 1 44
        11 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3106 ordered_query0111
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0156 :
    rowColumnCheck integerGrams directData pair2004 156 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0156
      44 46 2 25 0
      0 0 0 0
      pair_query2004.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0156
        2004 156 34 1 17 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 2 25 46
        139 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2950 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 25 2 46
        169 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2973 ordered_query0180
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 2 25 44
        169 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3084 ordered_query1719
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 2 44
        139 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3107 ordered_query0178
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0221 :
    rowColumnCheck integerGrams directData pair2004 221 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0221
      44 46 3 26 0
      0 0 0 0
      pair_query2004.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0221
        2004 221 34 1 17 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 3 26 46
        131 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2951 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 3 46
        161 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2974 ordered_query0247
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 3 26 44
        161 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3085 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 3 44
        131 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3108 ordered_query0245
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0285 :
    rowColumnCheck integerGrams directData pair2004 285 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0285
      44 46 4 27 0
      0 0 0 0
      pair_query2004.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0285
        2004 285 34 1 17 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 27 46
        7 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 4 46
        37 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 27 44
        37 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 4 44
        7 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0528 :
    rowColumnCheck integerGrams directData pair2004 528 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0528
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0528
      44 46 8 28 0
      0 0 0 0
      pair_query2004.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0528
        2004 528 34 1 17 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 8 28 46
        71 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2956 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 8 46
        101 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2976 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 28 44
        101 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3090 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 8 44
        71 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3110 ordered_query0580
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0755 :
    rowColumnCheck integerGrams directData pair2004 755 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0755
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0755
      44 46 12 29 0
      0 0 0 0
      pair_query2004.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0755
        2004 755 34 1 17 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 12 29 46
        67 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2960 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 29 12 46
        97 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2977 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 29 44
        97 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query1987
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 12 44
        67 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query0848
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_0966 :
    rowColumnCheck integerGrams directData pair2004 966 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair0966
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair0966
      44 46 16 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2004.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair0966
        2004 966 34 1 17 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 30 46
        1 1 17 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 30 16 46
        35 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2978 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 30 44
        35 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3098 ordered_query2054
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 16 44
        1 1 19 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0767 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2004_1017 :
    rowColumnCheck integerGrams directData pair2004 1017 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1017
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1017
      44 46 17 31 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2004.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1017
        2004 1017 34 1 17 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 31 46
        9 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2965 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 31 17 46
        43 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2979 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 31 44
        43 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3099 ordered_query2121
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 17 44
        9 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3113 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2004_1067 :
    rowColumnCheck integerGrams directData pair2004 1067 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1067
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1067
      44 46 18 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2004.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1067
        2004 1067 34 1 17 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 32 46
        137 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2966 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 32 18 46
        171 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2980 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 32 44
        171 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3100 ordered_query2188
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 18 44
        137 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3114 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2004_1116 :
    rowColumnCheck integerGrams directData pair2004 1116 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1116
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1116
      44 46 19 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2004.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1116
        2004 1116 34 1 17 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 33 46
        129 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2967 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 19 46
        163 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2981 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 33 44
        163 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3101 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 19 44
        129 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3115 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2004_1164 :
    rowColumnCheck integerGrams directData pair2004 1164 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1164
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1164
      44 46 20 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2004.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1164
        2004 1164 34 1 17 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 34 46
        5 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2968 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 20 46
        39 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2982 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 34 44
        39 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3102 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 20 44
        5 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3116 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2004_1211 :
    rowColumnCheck integerGrams directData pair2004 1211 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1211
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1211
      44 46 21 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2004.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1211
        2004 1211 34 1 17 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 35 46
        69 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2969 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 35 21 46
        103 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2983 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 35 44
        103 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3103 ordered_query2389
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 21 44
        69 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3117 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2004_1257 :
    rowColumnCheck integerGrams directData pair2004 1257 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1257
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1257
      44 46 22 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2004.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1257
        2004 1257 34 1 17 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 36 46
        65 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2970 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 36 22 46
        99 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2984 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 36 44
        99 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3104 ordered_query2456
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 22 44
        65 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3118 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2004_1821 :
    rowColumnCheck integerGrams directData pair2004 1821 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair1821
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair1821
      44 46 37 45 0
      0 0 0 0
      pair_query2004.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair1821
        2004 1821 34 1 17 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 45 46
        2 1 17 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 37 46
        32 1 37 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 45 44
        32 1 17 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 37 44
        2 1 37 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1487 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_2004 :
    rowColumnCheck integerGrams directData pair2004 2004 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair2004
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair2004
      44 46 44 46 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2004.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair2004
        2004 2004 34 1 17 17 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 46 46
        0 0 44 46 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2994 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 44 46
        34 1 27 27 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 46 44
        34 1 37 37 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 44 44
        0 0 46 44 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3126 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2004_2076 :
    rowColumnCheck integerGrams directData pair2004 2076 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair2076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair2076
      44 46 47 55 0
      0 0 0 0
      pair_query2004.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair2076
        2004 2076 34 1 17 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 55 46
        18 2 25 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 47 46
        48 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3003 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 55 44
        48 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3129 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 47 44
        18 2 27 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2004_2189 :
    rowColumnCheck integerGrams directData pair2004 2189 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair2189
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair2189
      44 46 54 56 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2004.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair2189
        2004 2189 34 1 17 18 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 56 46
        16 1 37 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 54 46
        50 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3004 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 56 44
        50 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 54 44
        16 1 39 27 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1587 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2004_2231 :
    rowColumnCheck integerGrams directData pair2004 2231 = true := by
  apply row_decoded_column integerGrams directData pair2004 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2004 pair2231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2004 pair2231
      44 46 57 65 0
      0 0 0 0
      pair_query2004.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2004 pair2231
        2004 2231 34 1 17 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2004 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 57 65 46
        19 2 21 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3005 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 65 57 46
        49 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3013 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 65 44
        49 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3139 ordered_query4399
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 57 44
        19 2 23 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3863
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
