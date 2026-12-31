/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch006.coefficient_1250_1010
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1250_1010 :
    rowColumnCheck integerGrams directData pair1250 1010 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1010
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1010
      22 29 17 24 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1250.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1010
        1250 1010 32 1 16 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 24 29
        72 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1491 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 17 29
        104 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1498 ordered_query1168
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 17 24 22
        104 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1960 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 17 22
        72 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1967 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1250_1060 :
    rowColumnCheck integerGrams directData pair1250 1060 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1060
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1060
      22 29 18 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1250.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1060
        1250 1060 32 1 16 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 25 29
        200 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1492 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 18 29
        232 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1499 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 25 22
        232 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1961 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 18 22
        200 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1968 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1250_1109 :
    rowColumnCheck integerGrams directData pair1250 1109 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1109
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1109
      22 29 19 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1250.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1109
        1250 1109 32 1 16 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 26 29
        192 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1493 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 26 19 29
        224 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1500 ordered_query1302
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 19 26 22
        224 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1962 ordered_query1764
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 19 22
        192 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1969 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1250_1157 :
    rowColumnCheck integerGrams directData pair1250 1157 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1157
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1157
      22 29 20 27 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1250.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1157
        1250 1157 32 1 16 14 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 27 29
        68 1 34 25 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 20 29
        100 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 27 22
        100 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 20 22
        68 1 35 24 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1424 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1250_1204 :
    rowColumnCheck integerGrams directData pair1250 1204 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1204
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1204
      22 29 21 28 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1250.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1204
        1250 1204 32 1 16 15 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 28 29
        4 1 34 25 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 21 29
        36 2 27 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1502 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 28 22
        36 2 23 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 21 22
        4 1 35 24 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1424 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1250_1250 :
    rowColumnCheck integerGrams directData pair1250 1250 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1250
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1250
      22 29 22 29 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1250.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1250
        1250 1250 32 1 16 16 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 29 29
        0 0 22 29 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 22 29
        32 1 36 36 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 29 22
        32 1 26 26 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 22 22
        0 0 29 22 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1965 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1250_1822 :
    rowColumnCheck integerGrams directData pair1250 1822 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1822
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair1822
      22 29 37 46 0
      0 0 0 0
      pair_query1250.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair1822
        1250 1822 32 1 16 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 37 46 29
        67 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1511 ordered_query3111
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 46 37 29
        99 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1520 ordered_query2508
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 37 46 22
        99 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1980 ordered_query3104
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 46 37 22
        67 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1989 ordered_query2501
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_2003 :
    rowColumnCheck integerGrams directData pair1250 2003 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2003
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair2003
      22 29 44 45 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1250.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair2003
        1250 2003 32 1 16 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 44 45 29
        65 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1518 ordered_query3044
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 45 44 29
        97 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1519 ordered_query2977
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 44 45 22
        97 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1987 ordered_query3037
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 45 44 22
        65 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1988 ordered_query2970
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1250_2077 :
    rowColumnCheck integerGrams directData pair1250 2077 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair2077
      22 29 47 56 0
      0 0 0 0
      pair_query1250.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair2077
        1250 2077 32 1 16 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 47 56 29
        83 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1521 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 47 29
        115 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1530 ordered_query3178
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 47 56 22
        115 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1990 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 47 22
        83 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1999 ordered_query3171
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_2188 :
    rowColumnCheck integerGrams directData pair1250 2188 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2188
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair2188
      22 29 54 55 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1250.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair2188
        1250 2188 32 1 16 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 54 55 29
        81 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1528 ordered_query3714
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 55 54 29
        113 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1529 ordered_query3647
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 54 55 22
        113 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1997 ordered_query3707
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 55 54 22
        81 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1998 ordered_query3640
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1250_2232 :
    rowColumnCheck integerGrams directData pair1250 2232 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair2232
      22 29 57 66 0
      0 0 0 0
      pair_query1250.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair2232
        1250 2232 32 1 16 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 57 66 29
        82 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1531 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 66 57 29
        114 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1540 ordered_query3848
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 57 66 22
        114 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2000 ordered_query4444
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 57 22
        82 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2009 ordered_query3841
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_2273 :
    rowColumnCheck integerGrams directData pair1250 2273 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2273
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair2273
      22 29 64 65 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1250.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair2273
        1250 2273 32 1 16 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 65 29
        80 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1538 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 65 64 29
        112 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1539 ordered_query4317
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 64 65 22
        112 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2007 ordered_query4377
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 64 22
        80 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2008 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1251_0029 :
    rowColumnCheck integerGrams directData pair1251 29 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0029
    29 pair_query0029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0029
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0029
      22 30 0 29 0
      0 0 0 0
      pair_query1251.permutations pair_query0029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0029
        1251 29 98 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0029
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 29 30
        66 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 0 30
        32 1 36 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 29 22
        32 1 10 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 0 22
        66 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1251_0286 :
    rowColumnCheck integerGrams directData pair1251 286 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0286
    286 pair_query0286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0286
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0286
      22 30 4 28 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1251.permutations pair_query0286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0286
        1251 286 98 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0286
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 28 30
        70 2 19 21 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 4 30
        36 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 28 22
        36 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 4 22
        70 2 24 8 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1251_0527 :
    rowColumnCheck integerGrams directData pair1251 527 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0527
    527 pair_query0527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0527
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0527
      22 30 8 27 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1251.permutations pair_query0527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0527
        1251 527 98 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0527
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 27 30
        6 2 19 21 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1482 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 8 30
        100 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 27 22
        100 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2018 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 8 22
        6 2 24 8 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2037 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1251_0749 :
    rowColumnCheck integerGrams directData pair1251 749 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0749
    749 pair_query0749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0749
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0749
      22 30 12 23 0
      0 0 0 0
      pair_query1251.permutations pair_query0749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0749
        1251 749 98 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0749
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 23 30
        2 1 16 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 12 30
        96 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 23 22
        96 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 12 22
        2 1 30 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1251_0804 :
    rowColumnCheck integerGrams directData pair1251 804 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0804
    804 pair_query0804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0804
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0804
      22 30 13 24 0
      0 0 0 0
      pair_query1251.permutations pair_query0804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0804
        1251 804 98 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0804
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 24 30
        10 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1487 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 13 30
        104 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1498 ordered_query0901
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 13 24 22
        104 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2023 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 13 22
        10 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1251_0858 :
    rowColumnCheck integerGrams directData pair1251 858 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0858
    858 pair_query0858.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0858
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0858
      22 30 14 25 0
      0 0 0 0
      pair_query1251.permutations pair_query0858.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0858
        1251 858 98 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0858
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 25 30
        138 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 14 30
        232 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1499 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 25 22
        232 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 14 22
        138 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1251_0911 :
    rowColumnCheck integerGrams directData pair1251 911 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0911
    911 pair_query0911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0911
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0911
      22 30 15 26 0
      0 0 0 0
      pair_query1251.permutations pair_query0911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0911
        1251 911 98 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0911
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 26 30
        130 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1489 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 26 15 30
        224 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1500 ordered_query1035
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 15 26 22
        224 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2025 ordered_query1764
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 15 22
        130 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1251_0972 :
    rowColumnCheck integerGrams directData pair1251 972 = true := by
  apply row_decoded_column integerGrams directData pair1251 pair0972
    972 pair_query0972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0972
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1251 pair0972
      22 30 16 36 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1251.permutations pair_query0972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1251 pair0972
        1251 972 98 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0972
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 36 30
        64 1 14 16 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 16 30
        34 1 26 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1510 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 36 22
        34 1 30 36 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 16 22
        64 1 6 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0244 (by decide +kernel))
  · exact scalar056_09

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
