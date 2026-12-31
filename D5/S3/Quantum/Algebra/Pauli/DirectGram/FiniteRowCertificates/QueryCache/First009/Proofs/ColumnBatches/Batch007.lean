/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch007.coefficient_0573_0627
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0573_0627 :
    rowColumnCheck integerGrams directData pair0573 627 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0627
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair0627
      9 15 10 12 0
      0 0 0 0
      pair_query0573.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair0627
        573 627 140 2 12 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 12 15
        128 1 32 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 10 15
        12 2 21 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0615 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 12 9
        12 2 27 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1015 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 10 9
        128 1 13 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0542 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0573_0684 :
    rowColumnCheck integerGrams directData pair0573 684 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair0684
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair0684
      9 15 11 13 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0573.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair0684
        573 684 140 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 13 15
        136 1 22 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0614 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 11 15
        4 1 21 23 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 13 9
        4 1 33 31 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1016 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 11 9
        136 1 33 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1018 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0573_1055 :
    rowColumnCheck integerGrams directData pair0573 1055 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1055
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair1055
      9 15 18 20 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0573.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair1055
        573 1055 140 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 18 20 15
        198 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0621 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 20 18 15
        74 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0623 ordered_query1221
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 18 20 9
        74 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1023 ordered_query1349
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 18 9
        198 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1025 ordered_query1215
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0573_1377 :
    rowColumnCheck integerGrams directData pair0573 1377 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1377
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair1377
      9 15 25 27 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0573.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair1377
        573 1377 140 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 25 27 15
        230 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0628 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 27 25 15
        106 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0630 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 27 9
        106 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1030 ordered_query1818
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 25 9
        230 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query1684
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0573_1650 :
    rowColumnCheck integerGrams directData pair0573 1650 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1650
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair1650
      9 15 32 34 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0573.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair1650
        573 1650 140 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 32 34 15
        228 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0635 ordered_query2293
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 34 32 15
        104 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0637 ordered_query2159
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 32 34 9
        104 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1037 ordered_query2287
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 34 32 9
        228 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1039 ordered_query2153
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0573_1874 :
    rowColumnCheck integerGrams directData pair0573 1874 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair1874
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair1874
      9 15 39 41 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0573.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair1874
        573 1874 140 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 39 41 15
        197 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0642 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 41 39 15
        73 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0644 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 41 9
        73 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1044 ordered_query2756
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 39 9
        197 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query2622
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0573_2109 :
    rowColumnCheck integerGrams directData pair0573 2109 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair2109
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair2109
      9 15 49 51 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0573.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair2109
        573 2109 140 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 49 51 15
        213 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0652 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 51 49 15
        89 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0654 ordered_query3298
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 49 51 9
        89 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1054 ordered_query3426
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 49 9
        213 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1056 ordered_query3292
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0573_2244 :
    rowColumnCheck integerGrams directData pair0573 2244 = true := by
  apply row_decoded_column integerGrams directData pair0573 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0573 pair2244
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0573 pair2244
      9 15 59 61 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0573.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0573 pair2244
        573 2244 140 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0573 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 59 61 15
        212 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0662 ordered_query4102
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 61 59 15
        88 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0664 ordered_query3968
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 59 61 9
        88 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1064 ordered_query4096
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 61 59 9
        212 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1066 ordered_query3962
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0574_0087 :
    rowColumnCheck integerGrams directData pair0574 87 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0087
    87 pair_query0087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0087
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0087
      9 16 1 21 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0574.permutations pair_query0087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0087
        574 87 78 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0087
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 21 16
        68 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0604 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 21 1 16
        10 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0624 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 21 9
        10 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query1416
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 1 9
        68 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0574_0342 :
    rowColumnCheck integerGrams directData pair0574 342 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0342
    342 pair_query0342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0342
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0342
      9 16 5 22 0
      0 0 0 0
      pair_query0574.permutations pair_query0342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0342
        574 342 78 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0342
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 22 16
        64 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0608 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 22 5 16
        14 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0625 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 22 9
        14 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1077 ordered_query1483
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 5 9
        64 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0574_0517 :
    rowColumnCheck integerGrams directData pair0574 517 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0517
    517 pair_query0517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0517
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0517
      9 16 8 17 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0574.permutations pair_query0517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0517
        574 517 78 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0517
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 17 16
        8 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0611 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 17 8 16
        70 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0620 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 17 9
        70 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query1148
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 8 9
        8 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0574_0574 :
    rowColumnCheck integerGrams directData pair0574 574 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0574
    574 pair_query0574.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0574
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0574
      9 16 9 16 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0574.permutations pair_query0574.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0574
        574 574 78 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0574
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 16 16
        0 0 9 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0612 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 16 9 16
        78 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0619 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 16 9
        78 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1081 ordered_query1081
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 9 9
        0 0 16 9 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1081 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0574_0634 :
    rowColumnCheck integerGrams directData pair0574 634 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0634
    634 pair_query0634.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0634
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0634
      9 16 10 19 0
      0 0 0 0
      pair_query0574.permutations pair_query0634.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0634
        574 634 78 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0634
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 19 16
        128 1 32 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 19 10 16
        206 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0622 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 19 9
        206 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1082 ordered_query1282
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 10 9
        128 1 4 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0574_0689 :
    rowColumnCheck integerGrams directData pair0574 689 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0689
    689 pair_query0689.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0689
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0689
      9 16 11 18 0
      0 0 0 0
      pair_query0574.permutations pair_query0689.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0689
        574 689 78 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0689
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 18 16
        136 1 22 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0614 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 18 11 16
        198 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0621 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 18 9
        198 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1083 ordered_query1215
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 11 9
        136 1 4 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0574_0800 :
    rowColumnCheck integerGrams directData pair0574 800 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair0800
    800 pair_query0800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair0800
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair0800
      9 16 13 20 0
      0 0 0 0
      pair_query0574.permutations pair_query0800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair0800
        574 800 78 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query0800
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 20 16
        4 1 21 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 20 13 16
        74 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0623 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 20 9
        74 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query1349
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 13 9
        4 1 4 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0574_1343 :
    rowColumnCheck integerGrams directData pair0574 1343 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair1343
    1343 pair_query1343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair1343
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair1343
      9 16 24 35 0
      0 0 0 0
      pair_query0574.permutations pair_query1343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair1343
        574 1343 78 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query1343
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 24 35 16
        102 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0627 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 35 24 16
        40 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0638 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 35 9
        40 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query2354
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 24 9
        102 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query1617
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0574_1501 :
    rowColumnCheck integerGrams directData pair0574 1501 = true := by
  apply row_decoded_column integerGrams directData pair0574 pair1501
    1501 pair_query1501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0574 pair1501
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0574 pair1501
      9 16 28 31 0
      0 0 0 0
      pair_query0574.permutations pair_query1501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0574 pair1501
        574 1501 78 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0574 pair_query1501
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 28 31 16
        42 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0631 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 31 28 16
        100 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0634 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 31 9
        100 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query2086
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 28 9
        42 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1885
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0575_0021 :
    rowColumnCheck integerGrams directData pair0575 21 = true := by
  apply row_decoded_column integerGrams directData pair0575 pair0021
    21 pair_query0021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0021
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0575 pair0021
      9 17 0 21 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0575.permutations pair_query0021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0575 pair0021
        575 21 70 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0575 pair_query0021
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 21 17
        76 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0603 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 21 0 17
        10 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0624 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 21 9
        10 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1139 ordered_query1416
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 0 9
        76 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0575_0280 :
    rowColumnCheck integerGrams directData pair0575 280 = true := by
  apply row_decoded_column integerGrams directData pair0575 pair0280
    280 pair_query0280.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0575 pair0280
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0575 pair0280
      9 17 4 22 0
      0 0 0 0
      pair_query0575.permutations pair_query0280.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0575 pair0280
        575 280 70 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0575 pair_query0280
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 22 17
        72 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0607 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 22 4 17
        14 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0625 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 22 9
        14 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1143 ordered_query1483
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 4 9
        72 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
