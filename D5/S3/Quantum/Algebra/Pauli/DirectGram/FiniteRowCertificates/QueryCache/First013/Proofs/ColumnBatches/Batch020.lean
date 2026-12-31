/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch020
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch020.coefficient_0827_0609
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0827_0609 :
    rowColumnCheck integerGrams directData pair0827 609 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair0609
    609 pair_query0609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair0609
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair0609
      13 47 9 51 0
      0 0 0 0
      pair_query0827.permutations pair_query0609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair0609
        827 609 89 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query0609
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 51 47
        4 1 31 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0880 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 51 9 47
        93 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0922 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 51 13
        93 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3158 ordered_query3430
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 9 13
        4 1 8 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0341 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0827_0774 :
    rowColumnCheck integerGrams directData pair0827 774 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair0774
    774 pair_query0774.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair0774
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair0774
      13 47 12 48 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0827.permutations pair_query0774.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair0774
        827 774 89 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query0774
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 48 47
        8 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0883 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 48 12 47
        81 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0919 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 48 13
        81 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query3229
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 12 13
        8 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0827_0827 :
    rowColumnCheck integerGrams directData pair0827 827 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair0827
    827 pair_query0827.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair0827
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair0827
      13 47 13 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0827.permutations pair_query0827.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair0827
        827 827 89 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query0827
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 47 47
        0 0 13 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0884 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 47 13 47
        89 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0918 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 47 13
        89 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query3162
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 13 13
        0 0 47 13 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3162 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0827_0883 :
    rowColumnCheck integerGrams directData pair0827 883 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair0883
    883 pair_query0883.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair0883
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair0883
      13 47 14 50 0
      0 0 0 0
      pair_query0827.permutations pair_query0883.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair0883
        827 883 89 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query0883
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 50 47
        128 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0885 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 50 14 47
        217 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0921 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 50 13
        217 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query3363
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 14 13
        128 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0827_0934 :
    rowColumnCheck integerGrams directData pair0827 934 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair0934
    934 pair_query0934.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair0934
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair0934
      13 47 15 49 0
      0 0 0 0
      pair_query0827.permutations pair_query0934.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair0934
        827 934 89 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query0934
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 49 47
        136 1 23 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0886 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 49 15 47
        209 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0920 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 49 13
        209 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query3296
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 15 13
        136 1 8 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0827_1868 :
    rowColumnCheck integerGrams directData pair0827 1868 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair1868
    1868 pair_query1868.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair1868
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair1868
      13 47 38 63 0
      0 0 0 0
      pair_query0827.permutations pair_query1868.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair1868
        827 1868 89 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query1868
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 38 63 47
        65 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0909 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 63 38 47
        24 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0934 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 63 13
        24 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query4234
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 38 13
        65 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query2559
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0827_1993 :
    rowColumnCheck integerGrams directData pair0827 1993 = true := by
  apply row_decoded_column integerGrams directData pair0827 pair1993
    1993 pair_query1993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0827 pair1993
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0827 pair1993
      13 47 43 58 0
      0 0 0 0
      pair_query0827.permutations pair_query1993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0827 pair1993
        827 1993 89 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0827 pair_query1993
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 43 58 47
        9 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0914 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 58 43 47
        80 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0929 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 58 13
        80 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query3899
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 43 13
        9 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query2894
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0828_0053 :
    rowColumnCheck integerGrams directData pair0828 53 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0053
    53 pair_query0053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0053
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0053
      13 48 0 53 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0828.permutations pair_query0053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0053
        828 53 81 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0053
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 53 48
        72 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0871 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 53 0 48
        25 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0924 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 53 13
        25 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3216 ordered_query3564
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 0 13
        72 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3269 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0828_0310 :
    rowColumnCheck integerGrams directData pair0828 310 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0310
    310 pair_query0310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0310
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0310
      13 48 4 52 0
      0 0 0 0
      pair_query0828.permutations pair_query0310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0310
        828 310 81 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0310
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 52 48
        76 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0875 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 52 4 48
        29 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0923 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 52 13
        29 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query3497
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 4 13
        76 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0828_0551 :
    rowColumnCheck integerGrams directData pair0828 551 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0551
    551 pair_query0551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0551
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0551
      13 48 8 51 0
      0 0 0 0
      pair_query0828.permutations pair_query0551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0551
        828 551 81 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0551
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 51 48
        12 2 25 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0879 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 51 8 48
        93 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0922 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 51 13
        93 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query3430
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 8 13
        12 2 6 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0828_0773 :
    rowColumnCheck integerGrams directData pair0828 773 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0773
    773 pair_query0773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0773
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0773
      13 48 12 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0828.permutations pair_query0773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0773
        828 773 81 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0773
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 47 48
        8 1 13 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0883 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 47 12 48
        89 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0918 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 47 13
        89 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3228 ordered_query3162
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 12 13
        8 1 18 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0723 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0828_0828 :
    rowColumnCheck integerGrams directData pair0828 828 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0828
    828 pair_query0828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0828
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0828
      13 48 13 48 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0828.permutations pair_query0828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0828
        828 828 81 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0828
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 48 48
        0 0 13 48 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0884 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 48 13 48
        81 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0919 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 48 13
        81 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3229 ordered_query3229
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 13 13
        0 0 48 13 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3229 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0828_0882 :
    rowColumnCheck integerGrams directData pair0828 882 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0882
    882 pair_query0882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0882
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0882
      13 48 14 49 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0828.permutations pair_query0882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0882
        828 882 81 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0882
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 49 48
        128 1 33 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0885 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 49 14 48
        209 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0920 ordered_query0986
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 14 49 13
        209 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3230 ordered_query3296
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 14 13
        128 1 38 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3265 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1543 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0828_0935 :
    rowColumnCheck integerGrams directData pair0828 935 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair0935
    935 pair_query0935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair0935
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair0935
      13 48 15 50 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0828.permutations pair_query0935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair0935
        828 935 81 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query0935
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 50 48
        136 1 23 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0886 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0958 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 50 15 48
        217 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0921 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 50 13
        217 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3231 ordered_query3363
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 15 13
        136 1 28 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3266 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1153 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0828_1275 :
    rowColumnCheck integerGrams directData pair0828 1275 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair1275
    1275 pair_query1275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1275
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair1275
      13 48 22 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0828.permutations pair_query1275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair1275
        828 1275 81 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query1275
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 22 54 48
        10 2 4 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0893 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 54 22 48
        91 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0925 ordered_query1522
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 22 54 13
        91 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3238 ordered_query3631
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 22 13
        10 2 6 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3270 ordered_query1487
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0181 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0828_1563 :
    rowColumnCheck integerGrams directData pair0828 1563 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair1563
    1563 pair_query1563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1563
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair1563
      13 48 29 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0828.permutations pair_query1563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair1563
        828 1563 81 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query1563
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 29 55 48
        42 2 4 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0900 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 55 29 48
        123 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0926 ordered_query1991
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 29 55 13
        123 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3245 ordered_query3698
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 29 13
        42 2 6 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3271 ordered_query1956
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0181 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0828_1802 :
    rowColumnCheck integerGrams directData pair0828 1802 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair1802
    1802 pair_query1802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1802
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair1802
      13 48 36 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0828.permutations pair_query1802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair1802
        828 1802 81 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query1802
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 36 56 48
        40 2 4 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0907 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 56 36 48
        121 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0927 ordered_query2460
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 36 56 13
        121 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3252 ordered_query3765
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 36 13
        40 2 6 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3272 ordered_query2425
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0181 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0828_1839 :
    rowColumnCheck integerGrams directData pair0828 1839 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair1839
    1839 pair_query1839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1839
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair1839
      13 48 37 63 0
      0 0 0 0
      pair_query0828.permutations pair_query1839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair1839
        828 1839 81 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query1839
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 37 63 48
        73 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0908 ordered_query4269
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 63 37 48
        24 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0934 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 63 13
        24 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query4234
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 63 37 13
        73 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3279 ordered_query2492
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0828_1948 :
    rowColumnCheck integerGrams directData pair0828 1948 = true := by
  apply row_decoded_column integerGrams directData pair0828 pair1948
    1948 pair_query1948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1948
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0828 pair1948
      13 48 41 62 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0828.permutations pair_query1948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0828 pair1948
        828 1948 81 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0828 pair_query1948
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 41 62 48
        77 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0912 ordered_query4202
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 62 41 48
        28 3 6 17 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0933 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 62 13
        28 3 14 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query4167
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 62 41 13
        77 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3278 ordered_query2760
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
