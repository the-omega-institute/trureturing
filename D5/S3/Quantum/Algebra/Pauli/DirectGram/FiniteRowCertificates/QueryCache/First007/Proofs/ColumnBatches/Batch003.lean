/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch003.coefficient_0450_0208
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0450_0208 :
    rowColumnCheck integerGrams directData pair0450 208 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair0208
    208 pair_query0208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair0208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair0208
      7 9 3 13 0
      0 0 0 0
      pair_query0450.permutations pair_query0208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair0208
        450 208 200 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query0208
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 13 9
        4 1 13 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 13 3 9
        204 2 23 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0482 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 13 7
        204 2 18 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query0878
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 3 7
        4 1 21 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0843 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0450_0268 :
    rowColumnCheck integerGrams directData pair0450 268 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair0268
    268 pair_query0268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair0268
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair0268
      7 9 4 10 0
      0 0 0 0
      pair_query0450.permutations pair_query0268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair0268
        450 268 200 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query0268
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 10 9
        128 1 11 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 10 4 9
        72 2 27 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0479 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 10 7
        72 2 21 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0607 ordered_query0677
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 4 7
        128 1 32 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0450_0331 :
    rowColumnCheck integerGrams directData pair0450 331 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair0331
    331 pair_query0331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair0331
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair0331
      7 9 5 11 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0450.permutations pair_query0331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair0331
        450 331 200 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query0331
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 11 9
        136 1 31 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 5 9
        64 1 33 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0480 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 11 7
        64 1 21 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0608 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 5 7
        136 1 22 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0614 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0450_0389 :
    rowColumnCheck integerGrams directData pair0450 389 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair0389
    389 pair_query0389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair0389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair0389
      7 9 6 8 0
      0 0 0 0
      pair_query0450.permutations pair_query0389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair0389
        450 389 200 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query0389
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 8 9
        8 1 31 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 6 9
        192 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 8 7
        192 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 6 7
        8 1 12 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0450_0450 :
    rowColumnCheck integerGrams directData pair0450 450 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair0450
    450 pair_query0450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair0450
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair0450
      7 9 7 9 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0450.permutations pair_query0450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair0450
        450 450 200 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query0450
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 9 9
        0 0 7 9 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 7 9
        200 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 9 7
        200 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 7 7
        0 0 9 7 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0610 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0450_1057 :
    rowColumnCheck integerGrams directData pair0450 1057 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair1057
    1057 pair_query1057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1057
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair1057
      7 9 18 22 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0450.permutations pair_query1057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair1057
        450 1057 200 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query1057
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 18 22 9
        14 3 4 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0487 ordered_query1483
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 22 18 9
        198 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0491 ordered_query1215
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 18 22 7
        198 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0621 ordered_query1481
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 22 18 7
        14 3 5 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0625 ordered_query1213
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0450_1379 :
    rowColumnCheck integerGrams directData pair0450 1379 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair1379
    1379 pair_query1379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1379
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair1379
      7 9 25 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0450.permutations pair_query1379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair1379
        450 1379 200 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query1379
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 25 29 9
        46 3 4 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0494 ordered_query1952
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 29 25 9
        230 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0498 ordered_query1684
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 25 29 7
        230 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0628 ordered_query1950
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 29 25 7
        46 3 5 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0632 ordered_query1682
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0450_1652 :
    rowColumnCheck integerGrams directData pair0450 1652 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair1652
    1652 pair_query1652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1652
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair1652
      7 9 32 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0450.permutations pair_query1652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair1652
        450 1652 200 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query1652
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 32 36 9
        44 3 4 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0501 ordered_query2421
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 36 32 9
        228 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0505 ordered_query2153
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 32 36 7
        228 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0635 ordered_query2419
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 36 32 7
        44 3 5 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0639 ordered_query2151
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0450_1876 :
    rowColumnCheck integerGrams directData pair0450 1876 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1876
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair1876
      7 9 39 43 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0450.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair1876
        450 1876 200 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 39 43 9
        13 3 4 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0508 ordered_query2890
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 43 39 9
        197 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0512 ordered_query2622
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 39 43 7
        197 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0642 ordered_query2888
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 43 39 7
        13 3 5 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0646 ordered_query2620
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0450_2111 :
    rowColumnCheck integerGrams directData pair0450 2111 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair2111
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair2111
      7 9 49 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0450.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair2111
        450 2111 200 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 53 9
        29 3 4 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0518 ordered_query3560
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 53 49 9
        213 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0522 ordered_query3292
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 49 53 7
        213 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0652 ordered_query3558
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 53 49 7
        29 3 5 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0656 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0450_2246 :
    rowColumnCheck integerGrams directData pair0450 2246 = true := by
  apply row_decoded_column integerGrams directData pair0450 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair2246
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0450 pair2246
      7 9 59 63 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0450.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0450 pair2246
        450 2246 200 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0450 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 59 63 9
        28 3 4 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0528 ordered_query4230
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 63 59 9
        212 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0532 ordered_query3962
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 59 63 7
        212 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0662 ordered_query4228
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 63 59 7
        28 3 5 9 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0666 ordered_query3960
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0451_0013 :
    rowColumnCheck integerGrams directData pair0451 13 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0013
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0013
      7 10 0 13 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0451.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0013
        451 13 72 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 0 13 10
        132 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0469 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 13 0 10
        204 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0482 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 13 7
        204 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0878
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 0 7
        132 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0007
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_0451_0078 :
    rowColumnCheck integerGrams directData pair0451 78 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0078
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0078
      7 10 1 12 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0451.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0078
        451 78 72 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 1 12 10
        140 2 19 24 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0470 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 12 1 10
        196 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0481 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 12 7
        196 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0811
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 1 7
        140 2 21 8 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0074
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0451_0146 :
    rowColumnCheck integerGrams directData pair0451 146 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0146
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0146
      7 10 2 15 0
      0 0 0 0
      pair_query0451.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0146
        451 146 72 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 15 10
        12 2 19 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0471 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 15 2 10
        68 1 23 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0484 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0922 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 15 7
        68 1 12 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query1012
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0513 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 2 7
        12 2 22 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0451_0209 :
    rowColumnCheck integerGrams directData pair0451 209 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0209
      7 10 3 14 0
      0 0 0 0
      pair_query0451.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0209
        451 209 72 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 14 10
        4 1 13 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 14 3 10
        76 2 23 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0483 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 14 7
        76 2 18 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0945
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 3 7
        4 1 22 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0883 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0451_0267 :
    rowColumnCheck integerGrams directData pair0451 267 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0267
      7 10 4 9 0
      0 0 0 0
      pair_query0451.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0267
        451 267 72 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 9 10
        128 1 11 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 4 10
        200 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 9 7
        200 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 4 7
        128 1 22 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0451_0328 :
    rowColumnCheck integerGrams directData pair0451 328 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0328
      7 10 5 8 0
      0 0 0 0
      pair_query0451.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0328
        451 328 72 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 8 10
        136 1 31 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 5 10
        192 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 8 7
        192 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 5 7
        136 1 12 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0451_0392 :
    rowColumnCheck integerGrams directData pair0451 392 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0392
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0392
      7 10 6 11 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0451.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0392
        451 392 72 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 11 10
        8 1 31 32 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 6 10
        64 1 33 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0480 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 11 7
        64 1 22 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 6 7
        8 1 22 21 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0451_0451 :
    rowColumnCheck integerGrams directData pair0451 451 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0451
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair0451
      7 10 7 10 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0451.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair0451
        451 451 72 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 10 10
        0 0 7 10 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 10 7 10
        72 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0479 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 10 7
        72 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0677
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 7 7
        0 0 10 7 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0677 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0451_1008 :
    rowColumnCheck integerGrams directData pair0451 1008 = true := by
  apply row_decoded_column integerGrams directData pair0451 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair1008
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0451 pair1008
      7 10 17 22 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0451.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0451 pair1008
        451 1008 72 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0451 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 17 22 10
        142 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0486 ordered_query1484
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 22 17 10
        198 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0491 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 22 7
        198 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0687 ordered_query1481
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 22 17 7
        142 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0692 ordered_query1146
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
