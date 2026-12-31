/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch002.coefficient_2201_0016
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2201_0016 :
    rowColumnCheck integerGrams directData pair2201 16 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0016
      55 56 0 16 0
      0 0 0 0
      pair_query2201.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0016
        2201 16 2 1 18 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 16 56
        51 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 0 56
        49 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 16 55
        49 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3752 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 0 55
        51 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_0083 :
    rowColumnCheck integerGrams directData pair2201 83 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0083
      55 56 1 17 0
      0 0 0 0
      pair_query2201.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0083
        2201 83 2 1 18 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 17 56
        59 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 1 56
        57 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3702 ordered_query0123
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 1 17 55
        57 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3753 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 1 55
        59 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3769 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_0149 :
    rowColumnCheck integerGrams directData pair2201 149 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0149
      55 56 2 18 0
      0 0 0 0
      pair_query2201.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0149
        2201 149 2 1 18 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 18 56
        187 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 18 2 56
        185 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3703 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 18 55
        185 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3754 ordered_query1261
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 2 55
        187 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3770 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_0214 :
    rowColumnCheck integerGrams directData pair2201 214 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0214
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0214
      55 56 3 19 0
      0 0 0 0
      pair_query2201.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0214
        2201 214 2 1 18 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 19 56
        179 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 3 56
        177 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3704 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 19 55
        177 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 3 55
        179 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_0278 :
    rowColumnCheck integerGrams directData pair2201 278 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0278
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0278
      55 56 4 20 0
      0 0 0 0
      pair_query2201.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0278
        2201 278 2 1 18 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 20 56
        55 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 4 56
        53 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3705 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 20 55
        53 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 4 55
        55 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3772 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_0521 :
    rowColumnCheck integerGrams directData pair2201 521 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0521
      55 56 8 21 0
      0 0 0 0
      pair_query2201.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0521
        2201 521 2 1 18 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 21 56
        119 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query1463
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 21 8 56
        117 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3706 ordered_query0592
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 8 21 55
        117 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3760 ordered_query1462
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 21 8 55
        119 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3773 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_0748 :
    rowColumnCheck integerGrams directData pair2201 748 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair0748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair0748
      55 56 12 22 0
      0 0 0 0
      pair_query2201.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair0748
        2201 748 2 1 18 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 22 56
        115 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query1530
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 22 12 56
        113 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3707 ordered_query0860
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 12 22 55
        113 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3764 ordered_query1529
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 22 12 55
        115 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3774 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_1295 :
    rowColumnCheck integerGrams directData pair2201 1295 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1295
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1295
      55 56 23 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2201.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1295
        2201 1295 2 1 18 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 30 56
        17 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 23 56
        19 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3715 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 30 55
        19 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3775 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 23 55
        17 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2201_1339 :
    rowColumnCheck integerGrams directData pair2201 1339 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1339
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1339
      55 56 24 31 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2201.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1339
        2201 1339 2 1 18 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 31 56
        25 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3709 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 31 24 56
        27 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3716 ordered_query1664
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 24 31 55
        27 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3776 ordered_query2132
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 24 55
        25 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3783 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2201_1382 :
    rowColumnCheck integerGrams directData pair2201 1382 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1382
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1382
      55 56 25 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2201.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1382
        2201 1382 2 1 18 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 32 56
        153 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3710 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 25 56
        155 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3717 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 32 55
        155 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3777 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 25 55
        153 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3784 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2201_1424 :
    rowColumnCheck integerGrams directData pair2201 1424 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1424
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1424
      55 56 26 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2201.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1424
        2201 1424 2 1 18 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 33 56
        145 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3711 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 26 56
        147 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3718 ordered_query1798
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 26 33 55
        147 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3778 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 26 55
        145 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3785 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2201_1465 :
    rowColumnCheck integerGrams directData pair2201 1465 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1465
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1465
      55 56 27 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2201.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1465
        2201 1465 2 1 18 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 34 56
        21 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3712 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 27 56
        23 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3719 ordered_query1865
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 27 34 55
        23 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3779 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 27 55
        21 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3786 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2201_1505 :
    rowColumnCheck integerGrams directData pair2201 1505 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1505
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1505
      55 56 28 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2201.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1505
        2201 1505 2 1 18 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 35 56
        85 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3713 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 28 56
        87 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3720 ordered_query1932
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 28 35 55
        87 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3780 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 28 55
        85 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3787 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2201_1544 :
    rowColumnCheck integerGrams directData pair2201 1544 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1544
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1544
      55 56 29 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2201.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1544
        2201 1544 2 1 18 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 36 56
        81 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3714 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 36 29 56
        83 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3721 ordered_query1999
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 29 36 55
        83 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3781 ordered_query2467
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 29 55
        81 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3788 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2201_1820 :
    rowColumnCheck integerGrams directData pair2201 1820 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair1820
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair1820
      55 56 37 44 0
      0 0 0 0
      pair_query2201.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair1820
        2201 1820 2 1 18 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 44 56
        50 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 37 56
        48 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3729 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 44 55
        48 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3789 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 37 55
        50 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_2026 :
    rowColumnCheck integerGrams directData pair2201 2026 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair2026
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair2026
      55 56 45 46 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2201.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair2026
        2201 2026 2 1 18 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 46 56
        16 1 28 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 45 56
        18 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3731 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 46 55
        18 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3797 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 45 55
        16 1 29 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2201_2075 :
    rowColumnCheck integerGrams directData pair2201 2075 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair2075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair2075
      55 56 47 54 0
      0 0 0 0
      pair_query2201.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair2075
        2201 2075 2 1 18 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 54 56
        34 1 18 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 47 56
        32 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 54 55
        32 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 47 55
        34 1 38 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_2201 :
    rowColumnCheck integerGrams directData pair2201 2201 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair2201
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair2201
      55 56 55 56 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2201.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair2201
        2201 2201 2 1 18 18 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 56 56
        0 0 55 56 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 55 56
        2 1 28 28 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 56 55
        2 1 38 38 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 55 55
        0 0 56 55 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3807 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2201_2230 :
    rowColumnCheck integerGrams directData pair2201 2230 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair2230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair2230
      55 56 57 64 0
      0 0 0 0
      pair_query2201.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair2230
        2201 2230 2 1 18 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 64 56
        35 2 21 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 57 56
        33 2 22 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 64 55
        33 2 21 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 57 55
        35 2 23 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3816 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2201_2276 :
    rowColumnCheck integerGrams directData pair2201 2276 = true := by
  apply row_decoded_column integerGrams directData pair2201 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2201 pair2276
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2201 pair2276
      55 56 65 66 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2201.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2201 pair2276
        2201 2276 2 1 18 19 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2201 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 66 56
        1 1 28 39 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 65 56
        3 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 66 55
        3 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3817 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 65 55
        1 1 29 38 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
