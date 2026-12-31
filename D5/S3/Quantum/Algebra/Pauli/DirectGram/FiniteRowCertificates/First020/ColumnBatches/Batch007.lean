/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch007.coefficient_1157_2003
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1157_2003 :
    rowColumnCheck integerGrams directData pair1157 2003 = true := by
  apply row_decoded_column integerGrams directData pair1157 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2003
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1157 pair2003
      20 27 44 45 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1157.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1157 pair2003
        1157 2003 32 1 14 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 45 27
        5 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1384 ordered_query3042
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 44 27
        37 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1385 ordered_query2975
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 44 45 20
        37 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1853 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 45 44 20
        5 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1854 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1157_2077 :
    rowColumnCheck integerGrams directData pair1157 2077 = true := by
  apply row_decoded_column integerGrams directData pair1157 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1157 pair2077
      20 27 47 56 0
      0 0 0 0
      pair_query1157.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1157 pair2077
        1157 2077 32 1 14 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 56 27
        23 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query3779
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 47 27
        55 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query3176
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 47 56 20
        55 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1856 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 56 47 20
        23 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1865 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1157_2188 :
    rowColumnCheck integerGrams directData pair1157 2188 = true := by
  apply row_decoded_column integerGrams directData pair1157 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2188
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1157 pair2188
      20 27 54 55 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1157.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1157 pair2188
        1157 2188 32 1 14 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 55 27
        21 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1394 ordered_query3712
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 54 27
        53 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1395 ordered_query3645
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 54 55 20
        53 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1863 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 55 54 20
        21 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1864 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1157_2232 :
    rowColumnCheck integerGrams directData pair1157 2232 = true := by
  apply row_decoded_column integerGrams directData pair1157 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1157 pair2232
      20 27 57 66 0
      0 0 0 0
      pair_query1157.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1157 pair2232
        1157 2232 32 1 14 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 66 27
        22 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query4449
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 57 27
        54 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query3846
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 57 66 20
        54 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1866 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 66 57 20
        22 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1875 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1157_2273 :
    rowColumnCheck integerGrams directData pair1157 2273 = true := by
  apply row_decoded_column integerGrams directData pair1157 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2273
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1157 pair2273
      20 27 64 65 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1157.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1157 pair2273
        1157 2273 32 1 14 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 65 27
        20 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1404 ordered_query4382
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 64 27
        52 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1405 ordered_query4315
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 64 65 20
        52 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1873 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 65 64 20
        20 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1874 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1158_0036 :
    rowColumnCheck integerGrams directData pair1158 36 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0036
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0036
      20 28 0 36 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1158.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0036
        1158 36 96 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 36 28
        6 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 0 28
        102 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1376 ordered_query0028
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 0 36 20
        102 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1876 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 0 20
        6 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1912 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1158_0293 :
    rowColumnCheck integerGrams directData pair1158 293 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0293
      20 28 4 35 0
      0 0 0 0
      pair_query1158.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0293
        1158 293 96 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 35 28
        2 1 14 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 4 28
        98 2 23 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query0296
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 4 35 20
        98 2 18 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1880 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 4 20
        2 1 25 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1158_0534 :
    rowColumnCheck integerGrams directData pair1158 534 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0534
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0534
      20 28 8 34 0
      0 0 0 0
      pair_query1158.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0534
        1158 534 96 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 34 28
        66 2 19 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query2306
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 8 28
        34 1 24 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 34 20
        34 1 15 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1884 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 34 8 20
        66 2 22 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1910 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1158_0756 :
    rowColumnCheck integerGrams directData pair1158 756 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0756
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0756
      20 28 12 30 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1158.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0756
        1158 756 96 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 30 28
        70 2 18 24 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1352 ordered_query2038
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 12 28
        38 2 21 9 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1370 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 30 20
        38 2 18 24 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1888 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 30 12 20
        70 2 21 9 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1906 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1158_0811 :
    rowColumnCheck integerGrams directData pair1158 811 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0811
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0811
      20 28 13 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1158.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0811
        1158 811 96 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 31 28
        78 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1353 ordered_query2105
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 31 13 28
        46 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1371 ordered_query0899
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 13 31 20
        46 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1889 ordered_query2097
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 31 13 20
        78 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1907 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1158_0865 :
    rowColumnCheck integerGrams directData pair1158 865 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0865
    865 pair_query0865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0865
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0865
      20 28 14 32 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1158.permutations pair_query0865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0865
        1158 865 96 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0865
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 32 28
        206 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1354 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 32 14 28
        174 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1372 ordered_query0966
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 14 32 20
        174 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1890 ordered_query2164
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 14 20
        206 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1908 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1158_0918 :
    rowColumnCheck integerGrams directData pair1158 918 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0918
    918 pair_query0918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0918
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0918
      20 28 15 33 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1158.permutations pair_query0918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0918
        1158 918 96 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0918
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 33 28
        198 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1355 ordered_query2239
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 33 15 28
        166 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1373 ordered_query1033
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 15 33 20
        166 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1891 ordered_query2231
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 33 15 20
        198 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1909 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1158_0965 :
    rowColumnCheck integerGrams directData pair1158 965 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair0965
    965 pair_query0965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0965
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair0965
      20 28 16 29 0
      0 0 0 0
      pair_query1158.permutations pair_query0965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair0965
        1158 965 96 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0965
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 29 28
        4 1 14 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 16 28
        100 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query1100
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 16 29 20
        100 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1892 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 16 20
        4 1 25 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1158_1158 :
    rowColumnCheck integerGrams directData pair1158 1158 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair1158
    1158 pair_query1158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1158
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair1158
      20 28 20 28 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1158.permutations pair_query1158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair1158
        1158 1158 96 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query1158
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 28 28
        0 0 20 28 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 20 28
        96 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1368 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 28 20
        96 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1896 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 20 20
        0 0 28 20 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1896 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1158_1203 :
    rowColumnCheck integerGrams directData pair1158 1203 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair1203
    1203 pair_query1203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1203
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair1203
      20 28 21 27 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1158.permutations pair_query1203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair1203
        1158 1203 96 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query1203
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 27 28
        64 1 34 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 21 28
        32 1 34 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 27 20
        32 1 25 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1897 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 21 20
        64 1 25 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1903 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1024 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1158_1244 :
    rowColumnCheck integerGrams directData pair1158 1244 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair1244
    1244 pair_query1244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair1244
      20 28 22 23 0
      0 0 0 0
      pair_query1158.permutations pair_query1244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair1244
        1158 1244 96 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query1244
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 23 28
        68 1 24 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 22 28
        36 2 25 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 23 20
        36 2 22 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1898 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 22 20
        68 1 15 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1899 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1158_1981 :
    rowColumnCheck integerGrams directData pair1158 1981 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair1981
    1981 pair_query1981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1981
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair1981
      20 28 43 46 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1158.permutations pair_query1981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair1981
        1158 1981 96 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query1981
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 46 28
        71 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1383 ordered_query3110
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 43 28
        39 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1386 ordered_query2909
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 43 46 20
        39 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1919 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 46 43 20
        71 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1922 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1158_2176 :
    rowColumnCheck integerGrams directData pair1158 2176 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair2176
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair2176
      20 28 53 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1158.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair2176
        1158 2176 96 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 56 28
        87 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3780
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 53 28
        55 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1396 ordered_query3579
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 53 56 20
        55 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1929 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 56 53 20
        87 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1932 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1158_2271 :
    rowColumnCheck integerGrams directData pair1158 2271 = true := by
  apply row_decoded_column integerGrams directData pair1158 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair2271
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1158 pair2271
      20 28 63 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1158.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1158 pair2271
        1158 2271 96 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1158 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 66 28
        86 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1403 ordered_query4450
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 63 28
        54 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1406 ordered_query4249
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 63 66 20
        54 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1939 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 66 63 20
        86 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1942 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
