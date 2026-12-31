/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch010.coefficient_2118_1030
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2118_1030 :
    rowColumnCheck integerGrams directData pair2118 1030 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair1030
    1030 pair_query1030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair1030
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair1030
      49 60 17 44 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query1030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair1030
        2118 1030 9 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query1030
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 44 60
        147 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3300 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 17 60
        154 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 44 49
        154 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4037 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 17 49
        147 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4064 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_1353 :
    rowColumnCheck integerGrams directData pair2118 1353 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair1353
    1353 pair_query1353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair1353
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair1353
      49 60 24 45 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query1353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair1353
        2118 1353 9 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query1353
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 45 60
        179 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3307 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 24 60
        186 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 45 49
        186 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4044 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 24 49
        179 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4065 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_1627 :
    rowColumnCheck integerGrams directData pair2118 1627 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair1627
    1627 pair_query1627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair1627
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair1627
      49 60 31 46 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query1627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair1627
        2118 1627 9 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query1627
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 46 60
        177 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3314 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 31 60
        184 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 46 49
        184 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4051 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 31 49
        177 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4066 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_2079 :
    rowColumnCheck integerGrams directData pair2118 2079 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2079
    2079 pair_query2079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2079
      49 60 47 58 0
      0 0 0 0
      pair_query2118.permutations pair_query2079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2079
        2118 2079 9 2 12 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2079
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 58 60
        136 1 18 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 47 60
        129 2 22 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 58 49
        129 2 25 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 47 49
        136 1 39 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1568 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2118_2097 :
    rowColumnCheck integerGrams directData pair2118 2097 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2097
    2097 pair_query2097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2097
      49 60 48 57 0
      0 0 0 0
      pair_query2118.permutations pair_query2097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2097
        2118 2097 9 2 12 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2097
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 57 60
        128 1 28 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 48 60
        137 2 21 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 57 49
        137 2 27 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 48 49
        128 1 19 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0798 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2118_2118 :
    rowColumnCheck integerGrams directData pair2118 2118 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2118
    2118 pair_query2118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2118
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2118
      49 60 49 60 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2118.permutations pair_query2118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2118
        2118 2118 9 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2118
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 60 60
        0 0 49 60 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 49 60
        9 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 60 49
        9 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 49 49
        0 0 60 49 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4069 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2118_2134 :
    rowColumnCheck integerGrams directData pair2118 2134 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2134
    2134 pair_query2134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2134
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2134
      49 60 50 59 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2118.permutations pair_query2134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2134
        2118 2134 9 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2134
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 59 60
        8 1 28 29 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3333 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 50 60
        1 1 22 23 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 59 49
        1 1 33 32 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4070 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 50 49
        8 1 39 38 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2119_0172 :
    rowColumnCheck integerGrams directData pair2119 172 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0172
    172 pair_query0172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0172
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0172
      49 61 2 41 0
      0 0 0 0
      pair_query2119.permutations pair_query0172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0172
        2119 172 141 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0172
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 41 61
        17 1 12 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 2 61
        156 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 41 49
        156 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 2 49
        17 1 34 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1362 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2119_0297 :
    rowColumnCheck integerGrams directData pair2119 297 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0297
    297 pair_query0297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0297
      49 61 4 39 0
      0 0 0 0
      pair_query2119.permutations pair_query0297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0297
        2119 297 141 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0297
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 39 61
        157 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 4 61
        16 1 22 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 39 49
        16 1 14 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 4 49
        157 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2119_0360 :
    rowColumnCheck integerGrams directData pair2119 360 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0360
    360 pair_query0360.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0360
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0360
      49 61 5 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2119.permutations pair_query0360.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0360
        2119 360 141 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0360
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 40 61
        149 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 5 61
        24 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 40 49
        24 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 5 49
        149 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2119_0418 :
    rowColumnCheck integerGrams directData pair2119 418 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0418
    418 pair_query0418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0418
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0418
      49 61 6 37 0
      0 0 0 0
      pair_query2119.permutations pair_query0418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0418
        2119 418 141 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0418
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 37 61
        21 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 6 61
        152 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 37 49
        152 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 6 49
        21 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2119_0479 :
    rowColumnCheck integerGrams directData pair2119 479 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0479
    479 pair_query0479.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0479
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0479
      49 61 7 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2119.permutations pair_query0479.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0479
        2119 479 141 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0479
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 38 61
        29 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3290 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 7 61
        144 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 38 49
        144 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4094 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 7 49
        29 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4125 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2119_0658 :
    rowColumnCheck integerGrams directData pair2119 658 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0658
    658 pair_query0658.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0658
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0658
      49 61 10 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2119.permutations pair_query0658.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0658
        2119 658 141 3 7 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0658
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 43 61
        85 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 10 61
        216 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 43 49
        216 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 10 49
        85 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2119_0875 :
    rowColumnCheck integerGrams directData pair2119 875 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0875
    875 pair_query0875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0875
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0875
      49 61 14 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2119.permutations pair_query0875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0875
        2119 875 141 3 7 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0875
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 42 61
        81 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 14 61
        220 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 42 49
        220 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4101 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 14 49
        81 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2119_2119 :
    rowColumnCheck integerGrams directData pair2119 2119 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair2119
    2119 pair_query2119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair2119
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair2119
      49 61 49 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2119.permutations pair_query2119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair2119
        2119 2119 141 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query2119
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 61 61
        0 0 49 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 49 61
        141 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 61 49
        141 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 49 49
        0 0 61 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4136 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2119_2150 :
    rowColumnCheck integerGrams directData pair2119 2150 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair2150
    2150 pair_query2150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair2150
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair2150
      49 61 51 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2119.permutations pair_query2150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair2150
        2119 2150 141 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query2150
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 59 61
        140 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 51 61
        1 1 22 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 59 49
        1 1 34 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 51 49
        140 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2120_0173 :
    rowColumnCheck integerGrams directData pair2120 173 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0173
    173 pair_query0173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0173
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0173
      49 62 2 42 0
      0 0 0 0
      pair_query2120.permutations pair_query0173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0173
        2120 173 205 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0173
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 42 62
        17 1 12 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 2 62
        220 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 42 49
        220 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 2 49
        17 1 35 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1402 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2120_0424 :
    rowColumnCheck integerGrams directData pair2120 424 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0424
    424 pair_query0424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0424
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0424
      49 62 6 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2120.permutations pair_query0424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0424
        2120 424 205 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0424
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 43 62
        21 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 6 62
        216 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 43 49
        216 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4160 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 6 49
        21 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2120_0539 :
    rowColumnCheck integerGrams directData pair2120 539 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0539
    539 pair_query0539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0539
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0539
      49 62 8 39 0
      0 0 0 0
      pair_query2120.permutations pair_query0539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0539
        2120 539 205 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0539
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 39 62
        221 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 8 62
        16 1 22 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 39 49
        16 1 15 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 8 49
        221 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
