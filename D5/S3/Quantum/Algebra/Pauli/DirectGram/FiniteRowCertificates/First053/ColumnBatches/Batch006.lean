/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch006.coefficient_2180_0922
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2180_0922 :
    rowColumnCheck integerGrams directData pair2180 922 = true := by
  apply row_decoded_column integerGrams directData pair2180 pair0922
    922 pair_query0922.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2180 pair0922
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2180 pair0922
      53 60 15 37 0
      0 0 0 0
      pair_query2180.permutations pair_query0922.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2180 pair0922
        2180 922 193 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2180 pair_query0922
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 37 60
        145 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 15 60
        80 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 37 53
        80 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 15 53
        145 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2180_2138 :
    rowColumnCheck integerGrams directData pair2180 2138 = true := by
  apply row_decoded_column integerGrams directData pair2180 pair2138
    2138 pair_query2138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2180 pair2138
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2180 pair2138
      53 60 50 63 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2180.permutations pair_query2138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2180 pair2138
        2180 2138 193 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2180 pair_query2138
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 63 60
        192 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 50 60
        1 1 26 23 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 63 53
        1 1 33 36 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 50 53
        192 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2180_2180 :
    rowColumnCheck integerGrams directData pair2180 2180 = true := by
  apply row_decoded_column integerGrams directData pair2180 pair2180
    2180 pair_query2180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2180 pair2180
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2180 pair2180
      53 60 53 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2180.permutations pair_query2180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2180 pair2180
        2180 2180 193 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2180 pair_query2180
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 60 60
        0 0 53 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 60 53 60
        193 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3611 ordered_query3611
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 53 60 53
        193 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4073 ordered_query4073
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 53 53
        0 0 60 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4073 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2181_0042 :
    rowColumnCheck integerGrams directData pair2181 42 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0042
    42 pair_query0042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0042
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0042
      53 61 0 42 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query2181.permutations pair_query0042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0042
        2181 42 69 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0042
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 42 61
        81 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3551 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 0 61
        20 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3593 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 42 53
        20 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4087 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 0 53
        81 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4129 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_2181_0301 :
    rowColumnCheck integerGrams directData pair2181 301 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0301
    301 pair_query0301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0301
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0301
      53 61 4 43 0
      0 0 0 0
      pair_query2181.permutations pair_query0301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0301
        2181 301 69 2 13 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0301
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 43 61
        85 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 4 61
        16 1 26 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 43 53
        16 1 14 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 4 53
        85 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2181_0537 :
    rowColumnCheck integerGrams directData pair2181 537 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0537
    537 pair_query0537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0537
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0537
      53 61 8 37 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query2181.permutations pair_query0537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0537
        2181 537 69 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0537
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 37 61
        21 2 19 20 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3559 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 8 61
        80 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3588 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 37 53
        80 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4095 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 8 53
        21 2 25 8 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4124 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_2181_0596 :
    rowColumnCheck integerGrams directData pair2181 596 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0596
    596 pair_query0596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0596
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0596
      53 61 9 38 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2181.permutations pair_query0596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0596
        2181 596 69 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0596
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 38 61
        29 3 13 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3560 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 38 9 61
        88 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3589 ordered_query0664
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 9 38 53
        88 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4096 ordered_query2599
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 9 53
        29 3 17 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4125 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2181_0654 :
    rowColumnCheck integerGrams directData pair2181 654 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0654
    654 pair_query0654.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0654
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0654
      53 61 10 39 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2181.permutations pair_query0654.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0654
        2181 654 69 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0654
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 39 61
        157 3 13 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3561 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 10 61
        216 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3590 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 39 53
        216 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4097 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 10 53
        157 3 17 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4126 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2181_0711 :
    rowColumnCheck integerGrams directData pair2181 711 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0711
    711 pair_query0711.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0711
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0711
      53 61 11 40 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2181.permutations pair_query0711.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0711
        2181 711 69 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0711
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 40 61
        149 3 13 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3562 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 40 11 61
        208 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3591 ordered_query0798
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 11 40 53
        208 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4098 ordered_query2733
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 11 53
        149 3 17 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4127 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2181_0767 :
    rowColumnCheck integerGrams directData pair2181 767 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair0767
    767 pair_query0767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair0767
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair0767
      53 61 12 41 0
      0 0 0 0
      pair_query2181.permutations pair_query0767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair0767
        2181 767 69 2 13 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query0767
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 41 61
        17 1 16 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 12 61
        84 2 23 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 41 53
        84 2 18 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 12 53
        17 1 34 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2181_1220 :
    rowColumnCheck integerGrams directData pair2181 1220 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair1220
    1220 pair_query1220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair1220
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair1220
      53 61 21 44 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2181.permutations pair_query1220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair1220
        2181 1220 69 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query1220
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 21 44 61
        23 3 10 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3572 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 44 21 61
        82 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3595 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 44 53
        82 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4108 ordered_query3001
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 21 53
        23 3 16 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4131 ordered_query1460
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2181_1515 :
    rowColumnCheck integerGrams directData pair2181 1515 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair1515
    1515 pair_query1515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair1515
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair1515
      53 61 28 45 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2181.permutations pair_query1515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair1515
        2181 1515 69 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query1515
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 45 61
        55 3 10 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3579 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 45 28 61
        114 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3596 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 45 53
        114 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4115 ordered_query3068
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 28 53
        55 3 16 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4132 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2181_1761 :
    rowColumnCheck integerGrams directData pair2181 1761 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair1761
    1761 pair_query1761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair1761
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair1761
      53 61 35 46 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2181.permutations pair_query1761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair1761
        2181 1761 69 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query1761
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 35 46 61
        53 3 10 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3586 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 46 35 61
        112 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3597 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 46 53
        112 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4122 ordered_query3135
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 35 53
        53 3 16 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4133 ordered_query2398
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2181_2083 :
    rowColumnCheck integerGrams directData pair2181 2083 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair2083
    2083 pair_query2083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair2083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair2083
      53 61 47 62 0
      0 0 0 0
      pair_query2181.permutations pair_query2083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair2083
        2181 2083 69 2 13 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query2083
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 62 61
        64 1 18 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 47 61
        5 2 23 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 62 53
        5 2 25 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 47 53
        64 1 39 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1568 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2181_2154 :
    rowColumnCheck integerGrams directData pair2181 2154 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair2154
    2154 pair_query2154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair2154
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair2154
      53 61 51 63 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2181.permutations pair_query2154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair2154
        2181 2154 69 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query2154
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 63 61
        68 1 38 39 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3602 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 51 61
        1 1 26 24 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3614 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 63 53
        1 1 34 36 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4138 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 51 53
        68 1 29 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4150 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1188 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2181_2163 :
    rowColumnCheck integerGrams directData pair2181 2163 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair2163
    2163 pair_query2163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair2163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair2163
      53 61 52 57 0
      0 0 0 0
      pair_query2181.permutations pair_query2163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair2163
        2181 2163 69 2 13 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query2163
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 57 61
        4 1 38 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 57 52 61
        65 2 21 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3608 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 57 53
        65 2 27 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query3872
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 52 53
        4 1 19 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0788 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2181_2181 :
    rowColumnCheck integerGrams directData pair2181 2181 = true := by
  apply row_decoded_column integerGrams directData pair2181 pair2181
    2181 pair_query2181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2181 pair2181
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2181 pair2181
      53 61 53 61 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2181.permutations pair_query2181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2181 pair2181
        2181 2181 69 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2181 pair_query2181
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 61 61
        0 0 53 61 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 61 53 61
        69 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3612 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 61 53
        69 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4140 ordered_query4140
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 53 53
        0 0 61 53 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4140 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2182_0041 :
    rowColumnCheck integerGrams directData pair2182 41 = true := by
  apply row_decoded_column integerGrams directData pair2182 pair0041
    41 pair_query0041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0041
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2182 pair0041
      53 62 0 41 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query2182.permutations pair_query0041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2182 pair0041
        2182 41 5 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0041
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 41 62
        81 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3551 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 0 62
        84 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3592 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 41 53
        84 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 0 53
        81 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query4195 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_2182_0295 :
    rowColumnCheck integerGrams directData pair2182 295 = true := by
  apply row_decoded_column integerGrams directData pair2182 pair0295
    295 pair_query0295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0295
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2182 pair0295
      53 62 4 37 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query2182.permutations pair_query0295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2182 pair0295
        2182 295 5 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0295
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 37 62
        85 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 4 62
        80 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 37 53
        80 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 4 53
        85 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_2182_0358 :
    rowColumnCheck integerGrams directData pair2182 358 = true := by
  apply row_decoded_column integerGrams directData pair2182 pair0358
    358 pair_query0358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0358
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2182 pair0358
      53 62 5 38 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2182.permutations pair_query0358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2182 pair0358
        2182 358 5 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0358
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 5 38 62
        93 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3556 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 38 5 62
        88 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3589 ordered_query0397
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 5 38 53
        88 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4159 ordered_query2599
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 5 53
        93 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query0388
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
