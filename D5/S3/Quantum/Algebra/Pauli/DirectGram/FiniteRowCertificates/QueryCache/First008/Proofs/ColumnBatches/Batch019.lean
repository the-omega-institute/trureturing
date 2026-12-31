/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch019
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch019.coefficient_0532_0532
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0532_0532 :
    rowColumnCheck integerGrams directData pair0532 532 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair0532
    532 pair_query0532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0532
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair0532
      8 32 8 32 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0532.permutations pair_query0532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair0532
        532 532 236 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0532
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 32 32
        0 0 8 32 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 8 32
        236 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 32 8
        236 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 8 8
        0 0 32 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2176 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2152 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0532_0591 :
    rowColumnCheck integerGrams directData pair0532 591 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair0591
    591 pair_query0591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair0591
      8 32 9 33 0
      0 0 0 0
      pair_query0532.permutations pair_query0591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair0591
        532 591 236 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0591
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 33 32
        8 1 2 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 9 32
        228 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query0635
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 9 33 8
        228 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2153 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 9 8
        8 1 26 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0532_0645 :
    rowColumnCheck integerGrams directData pair0532 645 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair0645
    645 pair_query0645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0645
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair0645
      8 32 10 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0532.permutations pair_query0645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair0645
        532 645 236 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0645
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 30 32
        136 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 10 32
        100 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query0702
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 10 30 8
        100 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2154 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 10 8
        136 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0532_0702 :
    rowColumnCheck integerGrams directData pair0532 702 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair0702
    702 pair_query0702.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0702
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair0702
      8 32 11 31 0
      0 0 0 0
      pair_query0532.permutations pair_query0702.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair0702
        532 702 236 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0702
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 31 32
        128 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 11 32
        108 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query0769
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 11 31 8
        108 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2155 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 11 8
        128 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0532_0867 :
    rowColumnCheck integerGrams directData pair0532 867 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair0867
    867 pair_query0867.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0867
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair0867
      8 32 14 34 0
      0 0 0 0
      pair_query0532.permutations pair_query0867.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair0867
        532 867 236 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0867
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 34 32
        140 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 14 32
        96 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query0970
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 14 34 8
        96 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2158 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 14 8
        140 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0532_1063 :
    rowColumnCheck integerGrams directData pair0532 1063 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair1063
    1063 pair_query1063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair1063
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair1063
      8 32 18 28 0
      0 0 0 0
      pair_query0532.permutations pair_query1063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair1063
        532 1063 236 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query1063
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 28 32
        206 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 18 32
        34 1 5 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 28 8
        34 1 32 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 18 8
        206 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0532_1201 :
    rowColumnCheck integerGrams directData pair0532 1201 = true := by
  apply row_decoded_column integerGrams directData pair0532 pair1201
    1201 pair_query1201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair1201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0532 pair1201
      8 32 21 25 0
      0 0 0 0
      pair_query0532.permutations pair_query1201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0532 pair1201
        532 1201 236 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0532 pair_query1201
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 25 32
        2 1 5 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 21 32
        238 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 25 8
        238 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2165 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 21 8
        2 1 32 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0533_0230 :
    rowColumnCheck integerGrams directData pair0533 230 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0230
    230 pair_query0230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0230
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0230
      8 33 3 35 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0533.permutations pair_query0230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0230
        533 230 228 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0230
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 35 33
        196 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 3 33
        32 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 35 8
        32 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2214 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 3 8
        196 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2246 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0533_0477 :
    rowColumnCheck integerGrams directData pair0533 477 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0477
    477 pair_query0477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0477
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0477
      8 33 7 36 0
      0 0 0 0
      pair_query0533.permutations pair_query0477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0477
        533 477 228 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0477
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 36 33
        192 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query2445
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 7 33
        36 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 36 8
        36 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2218 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 36 7 8
        192 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2247 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0533_0533 :
    rowColumnCheck integerGrams directData pair0533 533 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0533
    533 pair_query0533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0533
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0533
      8 33 8 33 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0533.permutations pair_query0533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0533
        533 533 228 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0533
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 33 33
        0 0 8 33 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 8 33
        228 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 33 8
        228 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2219 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 8 8
        0 0 33 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2219 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0533_0590 :
    rowColumnCheck integerGrams directData pair0533 590 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0590
    590 pair_query0590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0590
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0590
      8 33 9 32 0
      0 0 0 0
      pair_query0533.permutations pair_query0590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0590
        533 590 228 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0590
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 32 33
        8 1 2 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 9 33
        236 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 32 8
        236 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 9 8
        8 1 36 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0533_0646 :
    rowColumnCheck integerGrams directData pair0533 646 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0646
    646 pair_query0646.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0646
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0646
      8 33 10 31 0
      0 0 0 0
      pair_query0533.permutations pair_query0646.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0646
        533 646 228 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0646
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 31 33
        136 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 10 33
        108 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 31 8
        108 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2221 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 10 8
        136 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0533_0701 :
    rowColumnCheck integerGrams directData pair0533 701 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0701
    701 pair_query0701.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0701
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0701
      8 33 11 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0533.permutations pair_query0701.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0701
        533 701 228 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0701
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 30 33
        128 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 11 33
        100 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 30 8
        100 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2222 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 11 8
        128 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2241 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0533_0919 :
    rowColumnCheck integerGrams directData pair0533 919 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair0919
    919 pair_query0919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0919
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair0919
      8 33 15 34 0
      0 0 0 0
      pair_query0533.permutations pair_query0919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair0919
        533 919 228 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0919
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 34 33
        132 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 15 33
        96 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 34 8
        96 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2226 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 15 8
        132 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0533_1111 :
    rowColumnCheck integerGrams directData pair0533 1111 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair1111
    1111 pair_query1111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair1111
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair1111
      8 33 19 28 0
      0 0 0 0
      pair_query0533.permutations pair_query1111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair1111
        533 1111 228 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query1111
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 28 33
        198 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 19 33
        34 1 5 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 28 8
        34 1 33 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 19 8
        198 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2239 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0533_1202 :
    rowColumnCheck integerGrams directData pair0533 1202 = true := by
  apply row_decoded_column integerGrams directData pair0533 pair1202
    1202 pair_query1202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair1202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0533 pair1202
      8 33 21 26 0
      0 0 0 0
      pair_query0533.permutations pair_query1202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0533 pair1202
        533 1202 228 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0533 pair_query1202
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 26 33
        2 1 5 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 21 33
        230 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1440
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 21 26 8
        230 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2232 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 21 8
        2 1 33 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0534_0036 :
    rowColumnCheck integerGrams directData pair0534 36 = true := by
  apply row_decoded_column integerGrams directData pair0534 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0534 pair0036
      8 34 0 36 0
      0 0 0 0
      pair_query0534.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0534 pair0036
        534 36 96 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 36 34
        68 1 10 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 0 34
        36 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 36 8
        36 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2278 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 0 8
        68 1 26 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0534_0293 :
    rowColumnCheck integerGrams directData pair0534 293 = true := by
  apply row_decoded_column integerGrams directData pair0534 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0293
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0534 pair0293
      8 34 4 35 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0534.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0534 pair0293
        534 293 96 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 35 34
        64 1 20 26 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 4 34
        32 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 35 8
        32 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 4 8
        64 1 36 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2313 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0534_0534 :
    rowColumnCheck integerGrams directData pair0534 534 = true := by
  apply row_decoded_column integerGrams directData pair0534 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0534
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0534 pair0534
      8 34 8 34 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0534.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0534 pair0534
        534 534 96 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 34 34
        0 0 8 34 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 8 34
        96 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 34 8
        96 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2286 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 8 8
        0 0 34 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2312 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2286 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
