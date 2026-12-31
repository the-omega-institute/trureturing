/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/Columns07
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2258_2143 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/Columns07.coefficient_2258_2143
   digest: Exact coefficient_2258_2143 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2258_2143 :
    rowColumnCheck integerGrams directData pair2258 2143 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair2143
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair2143
      61 62 51 52 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2258.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair2143
        2258 2143 64 1 19 18 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 52 62
        1 1 34 25 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 51 62
        65 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4139 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 52 61
        65 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 51 61
        1 1 35 24 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1424 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2258_2229 :
    rowColumnCheck integerGrams directData pair2258 2229 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair2229
      61 62 57 63 0
      0 0 0 0
      pair_query2258.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair2229
        2258 2229 64 1 19 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 63 62
        4 1 19 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 57 62
        68 1 29 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 63 61
        68 1 19 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 57 61
        4 1 29 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2258_2258 :
    rowColumnCheck integerGrams directData pair2258 2258 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair2258
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair2258
      61 62 61 62 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2258.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair2258
        2258 2258 64 1 19 19 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 62 62
        0 0 61 62 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 61 62
        64 1 39 39 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 62 61
        64 1 29 29 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 61 61
        0 0 62 61 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4215 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2259_0008 :
    rowColumnCheck integerGrams directData pair2259 8 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0008
      61 63 0 8 0
      0 0 0 0
      pair_query2259.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0008
        2259 8 68 1 19 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 8 63
        20 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4087 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 0 63
        80 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 8 61
        80 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 0 61
        20 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2259_0075 :
    rowColumnCheck integerGrams directData pair2259 75 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0075
      61 63 1 9 0
      0 0 0 0
      pair_query2259.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0075
        2259 75 68 1 19 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 1 9 63
        28 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4088 ordered_query0666
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 9 1 63
        88 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4096 ordered_query0130
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 1 9 61
        88 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4222 ordered_query0664
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 9 1 61
        28 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4230 ordered_query0128
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2259_0141 :
    rowColumnCheck integerGrams directData pair2259 141 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0141
      61 63 2 10 0
      0 0 0 0
      pair_query2259.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0141
        2259 141 68 1 19 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 10 63
        156 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 2 63
        216 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 10 61
        216 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 2 61
        156 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2259_0206 :
    rowColumnCheck integerGrams directData pair2259 206 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0206
      61 63 3 11 0
      0 0 0 0
      pair_query2259.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0206
        2259 206 68 1 19 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 3 11 63
        148 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4090 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 11 3 63
        208 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4098 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 11 61
        208 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4224 ordered_query0798
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 3 61
        148 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4232 ordered_query0262
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2259_0270 :
    rowColumnCheck integerGrams directData pair2259 270 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0270
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0270
      61 63 4 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2259.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0270
        2259 270 68 1 19 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 12 63
        16 1 14 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 4 63
        84 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4099 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 12 61
        84 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4225 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 4 61
        16 1 16 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0644 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2259_0333 :
    rowColumnCheck integerGrams directData pair2259 333 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0333
      61 63 5 13 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2259.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0333
        2259 333 68 1 19 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 13 63
        24 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4092 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 13 5 63
        92 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4100 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 13 61
        92 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4226 ordered_query0932
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 5 61
        24 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4234 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2259_0395 :
    rowColumnCheck integerGrams directData pair2259 395 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0395
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0395
      61 63 6 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2259.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0395
        2259 395 68 1 19 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 14 63
        152 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4093 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 6 63
        220 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4101 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 14 61
        220 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4227 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 6 61
        152 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4235 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2259_0456 :
    rowColumnCheck integerGrams directData pair2259 456 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0456
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0456
      61 63 7 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2259.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0456
        2259 456 68 1 19 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 15 63
        144 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4094 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 15 7 63
        212 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4102 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 15 61
        212 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4228 ordered_query1066
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 7 61
        144 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4236 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2259_0957 :
    rowColumnCheck integerGrams directData pair2259 957 = true := by
  apply row_decoded_column integerGrams directData pair2259 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2259 pair0957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2259 pair0957
      61 63 16 21 0
      0 0 0 0
      pair_query2259.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2259 pair0957
        2259 957 68 1 19 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2259 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 21 63
        22 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 16 63
        82 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4108 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 21 61
        82 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 16 61
        22 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4242 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
