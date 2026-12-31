/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch015.coefficient_1638_1372
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1638_1372 :
    rowColumnCheck integerGrams directData pair1638 1372 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair1372
    1372 pair_query1372.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1372
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair1372
      31 57 24 64 0
      0 0 0 0
      pair_query1638.permutations pair_query1372.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair1372
        1638 1372 56 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1372
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 64 57
        2 1 31 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2101 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 64 24 57
        58 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2141 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 64 31
        58 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query4319
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 24 31
        2 1 9 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0381 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1638_1603 :
    rowColumnCheck integerGrams directData pair1638 1603 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair1603
    1603 pair_query1603.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1603
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair1603
      31 57 30 58 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1638.permutations pair_query1603.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair1603
        1638 1603 56 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1603
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 58 57
        8 1 16 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2107 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 58 30 57
        48 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2135 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 58 31
        48 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3917
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 30 31
        8 1 9 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0366 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1638_1638 :
    rowColumnCheck integerGrams directData pair1638 1638 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair1638
    1638 pair_query1638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1638
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair1638
      31 57 31 57 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1638.permutations pair_query1638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair1638
        1638 1638 56 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1638
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 57 57
        0 0 31 57 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2108 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 57 31 57
        56 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2134 ordered_query2134
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 31 57 31
        56 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3850 ordered_query3850
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 31 31
        0 0 57 31 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3850 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1638_1676 :
    rowColumnCheck integerGrams directData pair1638 1676 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair1676
    1676 pair_query1676.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1676
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair1676
      31 57 32 60 0
      0 0 0 0
      pair_query1638.permutations pair_query1676.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair1676
        1638 1676 56 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1676
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 60 57
        128 1 36 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2109 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 60 32 57
        184 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2137 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 60 31
        184 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3851 ordered_query4051
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 32 31
        128 1 9 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0386 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1638_1709 :
    rowColumnCheck integerGrams directData pair1638 1709 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair1709
    1709 pair_query1709.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1709
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair1709
      31 57 33 59 0
      0 0 0 0
      pair_query1638.permutations pair_query1709.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair1709
        1638 1709 56 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1709
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 59 57
        136 1 26 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 59 33 57
        176 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2136 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 59 31
        176 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query3984
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 33 31
        136 1 9 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0396 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1638_1861 :
    rowColumnCheck integerGrams directData pair1638 1861 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair1861
    1861 pair_query1861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1861
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair1861
      31 57 38 56 0
      0 0 0 0
      pair_query1638.permutations pair_query1861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair1861
        1638 1861 56 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1861
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 38 56 57
        33 2 2 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2115 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 56 38 57
        25 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2133 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 56 31
        25 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query3783
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 38 31
        33 2 24 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2577
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1638_2049 :
    rowColumnCheck integerGrams directData pair1638 2049 = true := by
  apply row_decoded_column integerGrams directData pair1638 pair2049
    2049 pair_query2049.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair2049
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1638 pair2049
      31 57 46 48 0
      0 0 0 0
      pair_query1638.permutations pair_query2049.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1638 pair2049
        1638 2049 56 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1638 pair_query2049
        holo_map056 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 46 48 57
        9 2 7 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2123 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 48 46 57
        49 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2125 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 48 31
        49 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3247
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 46 31
        9 2 24 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query3113
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1639_0066 :
    rowColumnCheck integerGrams directData pair1639 66 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair0066
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair0066
      31 58 0 66 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1639.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair0066
        1639 66 48 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 0 66 58
        40 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2077 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 66 0 58
        24 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2143 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 66 31
        24 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3886 ordered_query4453
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 0 31
        40 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3952 ordered_query0031
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1639_1001 :
    rowColumnCheck integerGrams directData pair1639 1001 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1001
      31 58 16 65 0
      0 0 0 0
      pair_query1639.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1001
        1639 1001 48 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 65 58
        42 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2093 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 65 16 58
        26 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2142 ordered_query1130
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 16 65 31
        26 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3902 ordered_query4386
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 16 31
        42 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1639_1329 :
    rowColumnCheck integerGrams directData pair1639 1329 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1329
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1329
      31 58 23 64 0
      0 0 0 0
      pair_query1639.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1329
        1639 1329 48 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 23 64 58
        10 2 25 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2100 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 64 23 58
        58 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2141 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 64 31
        58 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query4319
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 23 31
        10 2 7 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query1572
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1639_1602 :
    rowColumnCheck integerGrams directData pair1639 1602 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1602
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1602
      31 58 30 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1639.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1602
        1639 1602 48 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 57 58
        8 1 16 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2107 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 57 30 58
        56 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2134 ordered_query2068
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 30 57 31
        56 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3916 ordered_query3850
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 30 31
        8 1 19 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0766 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1639_1639 :
    rowColumnCheck integerGrams directData pair1639 1639 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1639
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1639
      31 58 31 58 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1639.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1639
        1639 1639 48 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 58 58
        0 0 31 58 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 58 31 58
        48 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2135 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 58 31
        48 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3917
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 31 31
        0 0 58 31 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3917 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1639_1675 :
    rowColumnCheck integerGrams directData pair1639 1675 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1675
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1675
      31 58 32 59 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1639.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1675
        1639 1675 48 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 59 58
        128 1 36 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2109 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 59 32 58
        176 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2136 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 59 31
        176 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3918 ordered_query3984
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 32 31
        128 1 39 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3945 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1586 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1639_1710 :
    rowColumnCheck integerGrams directData pair1639 1710 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1710
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1710
      31 58 33 60 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1639.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1710
        1639 1710 48 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 60 58
        136 1 26 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2110 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 60 33 58
        184 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2137 ordered_query2269
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 33 60 31
        184 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3919 ordered_query4051
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 33 31
        136 1 29 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3946 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1196 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1639_1744 :
    rowColumnCheck integerGrams directData pair1639 1744 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1744
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1744
      31 58 34 61 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1639.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1744
        1639 1744 48 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 61 58
        12 2 4 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2111 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 61 34 58
        60 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2138 ordered_query2336
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 34 61 31
        60 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3920 ordered_query4118
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 34 31
        12 2 7 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3947 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0209 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1639_1777 :
    rowColumnCheck integerGrams directData pair1639 1777 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1777
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1777
      31 58 35 62 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1639.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1777
        1639 1777 48 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 62 58
        76 2 4 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2112 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 62 35 58
        124 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2139 ordered_query2403
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 35 62 31
        124 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3921 ordered_query4185
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 35 31
        76 2 7 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3948 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0209 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1639_1809 :
    rowColumnCheck integerGrams directData pair1639 1809 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1809
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1809
      31 58 36 63 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1639.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1809
        1639 1809 48 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 63 58
        72 2 4 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2113 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 63 36 58
        120 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2140 ordered_query2470
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 36 63 31
        120 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3922 ordered_query4252
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 36 31
        72 2 7 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3949 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0209 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1639_1832 :
    rowColumnCheck integerGrams directData pair1639 1832 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1832
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair1832
      31 58 37 56 0
      0 0 0 0
      pair_query1639.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair1832
        1639 1832 48 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 37 56 58
        41 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2114 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 56 37 58
        25 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2133 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 56 31
        25 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query3783
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 37 31
        41 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3942 ordered_query2510
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1639_2013 :
    rowColumnCheck integerGrams directData pair1639 2013 = true := by
  apply row_decoded_column integerGrams directData pair1639 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair2013
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1639 pair2013
      31 58 44 55 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1639.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1639 pair2013
        1639 2013 48 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1639 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 44 55 58
        43 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2121 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 55 44 58
        27 3 6 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2132 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 55 31
        27 3 16 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3930 ordered_query3716
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 44 31
        43 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3941 ordered_query2979
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
