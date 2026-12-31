/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch043
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch043.coefficient_0259_1914
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0259_1914 :
    rowColumnCheck integerGrams directData pair0259 1914 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair1914
    1914 pair_query1914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair1914
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair1914
      3 64 40 54 0
      0 0 0 0
      pair_query0259.permutations pair_query1914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair1914
        259 1914 146 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query1914
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 54 64
        1 1 3 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 40 64
        147 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 54 3
        147 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 40 3
        1 1 37 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0259_2008 :
    rowColumnCheck integerGrams directData pair0259 2008 = true := by
  apply row_decoded_column integerGrams directData pair0259 pair2008
    2008 pair_query2008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0259 pair2008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0259 pair2008
      3 64 44 50 0
      0 0 0 0
      pair_query0259.permutations pair_query2008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0259 pair2008
        259 2008 146 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0259 pair_query2008
        holo_map146 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 50 64
        131 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 44 64
        17 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 50 3
        17 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 44 3
        131 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_0260 :
    rowColumnCheck integerGrams directData pair0260 260 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair0260
    260 pair_query0260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair0260
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair0260
      3 65 3 65 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0260.permutations pair_query0260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair0260
        260 260 178 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query0260
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 65 65
        0 0 3 65 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 3 65
        178 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 65 3
        178 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 3 3
        0 0 65 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4358 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0260_1149 :
    rowColumnCheck integerGrams directData pair0260 1149 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1149
    1149 pair_query1149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1149
      3 65 19 66 0
      0 0 0 0
      pair_query0260.permutations pair_query1149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1149
        260 1149 178 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1149
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 66 65
        2 1 3 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 19 65
        176 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 66 3
        176 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 19 3
        2 1 29 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1325 :
    rowColumnCheck integerGrams directData pair0260 1325 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1325
    1325 pair_query1325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1325
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1325
      3 65 23 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0260.permutations pair_query1325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1325
        260 1325 178 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1325
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 60 65
        162 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 23 65
        16 1 3 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 60 3
        16 1 18 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 23 3
        162 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0260_1367 :
    rowColumnCheck integerGrams directData pair0260 1367 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1367
    1367 pair_query1367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1367
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1367
      3 65 24 59 0
      0 0 0 0
      pair_query0260.permutations pair_query1367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1367
        260 1367 178 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1367
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 59 65
        170 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 24 65
        24 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 59 3
        24 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 24 3
        170 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1408 :
    rowColumnCheck integerGrams directData pair0260 1408 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1408
    1408 pair_query1408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1408
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1408
      3 65 25 58 0
      0 0 0 0
      pair_query0260.permutations pair_query1408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1408
        260 1408 178 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1408
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 58 65
        42 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 25 65
        152 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 58 3
        152 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 25 3
        42 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1448 :
    rowColumnCheck integerGrams directData pair0260 1448 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1448
    1448 pair_query1448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1448
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1448
      3 65 26 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0260.permutations pair_query1448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1448
        260 1448 178 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1448
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 57 65
        34 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 26 65
        144 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 57 3
        144 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 26 3
        34 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0260_1714 :
    rowColumnCheck integerGrams directData pair0260 1714 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1714
    1714 pair_query1714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1714
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1714
      3 65 33 64 0
      0 0 0 0
      pair_query0260.permutations pair_query1714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1714
        260 1714 178 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1714
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 64 65
        32 1 3 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 33 65
        146 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 64 3
        146 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4388 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 33 3
        32 1 29 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1173 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_1915 :
    rowColumnCheck integerGrams directData pair0260 1915 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair1915
    1915 pair_query1915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair1915
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair1915
      3 65 40 55 0
      0 0 0 0
      pair_query0260.permutations pair_query1915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair1915
        260 1915 178 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query1915
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 55 65
        1 1 3 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 55 40 65
        179 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0256 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 55 3
        179 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query3688
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 40 3
        1 1 38 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0260_2030 :
    rowColumnCheck integerGrams directData pair0260 2030 = true := by
  apply row_decoded_column integerGrams directData pair0260 pair2030
    2030 pair_query2030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0260 pair2030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0260 pair2030
      3 65 45 50 0
      0 0 0 0
      pair_query0260.permutations pair_query2030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0260 pair2030
        260 2030 178 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0260 pair_query2030
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 50 65
        163 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 45 65
        17 1 3 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 50 3
        17 1 38 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 45 3
        163 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_0261 :
    rowColumnCheck integerGrams directData pair0261 261 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair0261
    261 pair_query0261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair0261
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair0261
      3 66 3 66 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0261.permutations pair_query0261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair0261
        261 261 176 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query0261
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 66 66
        0 0 3 66 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 66 3 66
        176 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0267 ordered_query0267
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 3 66 3
        176 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4425 ordered_query4425
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 3 3
        0 0 66 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4425 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0261_1148 :
    rowColumnCheck integerGrams directData pair0261 1148 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1148
    1148 pair_query1148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1148
      3 66 19 65 0
      0 0 0 0
      pair_query0261.permutations pair_query1148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1148
        261 1148 176 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1148
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 65 66
        2 1 3 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 65 19 66
        178 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0266 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 65 3
        178 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4441 ordered_query4358
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 19 3
        2 1 39 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1455 :
    rowColumnCheck integerGrams directData pair0261 1455 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1455
    1455 pair_query1455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1455
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1455
      3 66 26 64 0
      0 0 0 0
      pair_query0261.permutations pair_query1455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1455
        261 1455 176 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1455
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 64 66
        34 1 3 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 26 66
        146 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query1808
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 26 64 3
        146 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4448 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 26 3
        34 1 39 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1605 :
    rowColumnCheck integerGrams directData pair0261 1605 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1605
    1605 pair_query1605.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1605
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1605
      3 66 30 60 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0261.permutations pair_query1605.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1605
        261 1605 176 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1605
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 60 66
        160 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 30 66
        16 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 60 3
        16 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 30 3
        160 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4482 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0261_1640 :
    rowColumnCheck integerGrams directData pair0261 1640 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1640
    1640 pair_query1640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1640
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1640
      3 66 31 59 0
      0 0 0 0
      pair_query0261.permutations pair_query1640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1640
        261 1640 176 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1640
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 59 66
        168 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 31 66
        24 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 59 3
        24 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 31 3
        168 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4481 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1674 :
    rowColumnCheck integerGrams directData pair0261 1674 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1674
    1674 pair_query1674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1674
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1674
      3 66 32 58 0
      0 0 0 0
      pair_query0261.permutations pair_query1674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1674
        261 1674 176 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1674
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 58 66
        40 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 32 66
        152 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 58 3
        152 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 32 3
        40 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0261_1707 :
    rowColumnCheck integerGrams directData pair0261 1707 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1707
    1707 pair_query1707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1707
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1707
      3 66 33 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0261.permutations pair_query1707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1707
        261 1707 176 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1707
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 57 66
        32 1 3 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 33 66
        144 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 57 3
        144 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 33 3
        32 1 19 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0773 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0261_1916 :
    rowColumnCheck integerGrams directData pair0261 1916 = true := by
  apply row_decoded_column integerGrams directData pair0261 pair1916
    1916 pair_query1916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1916
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0261 pair1916
      3 66 40 56 0
      0 0 0 0
      pair_query0261.permutations pair_query1916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0261 pair1916
        261 1916 176 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1916
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 56 66
        1 1 3 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 56 40 66
        177 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0257 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 56 3
        177 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4462 ordered_query3755
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 40 3
        1 1 39 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1573 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
