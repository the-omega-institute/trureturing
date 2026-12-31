/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch012.coefficient_1067_1116
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1067_1116 :
    rowColumnCheck integerGrams directData pair1067 1116 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1116
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair1116
      18 32 19 33 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1067.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair1116
        1067 1116 34 1 12 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 33 32
        8 1 24 36 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 33 19 32
        42 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1239 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 33 18
        42 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2163 ordered_query2229
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 19 18
        8 1 26 34 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1074 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1067_1164 :
    rowColumnCheck integerGrams directData pair1067 1164 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1164
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair1164
      18 32 20 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1067.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair1164
        1067 1164 34 1 12 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 34 32
        140 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1226 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 34 20 32
        174 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1240 ordered_query1372
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 20 34 18
        174 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2164 ordered_query2296
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 20 18
        140 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2178 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1067_1211 :
    rowColumnCheck integerGrams directData pair1067 1211 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1211
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair1211
      18 32 21 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1067.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair1211
        1067 1211 34 1 12 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 35 32
        204 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1227 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 35 21 32
        238 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1241 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 35 18
        238 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2165 ordered_query2363
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 21 18
        204 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2179 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1067_1257 :
    rowColumnCheck integerGrams directData pair1067 1257 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1257
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair1257
      18 32 22 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1067.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair1257
        1067 1257 34 1 12 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 36 32
        200 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1228 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 36 22 32
        234 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1242 ordered_query1506
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 22 36 18
        234 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2166 ordered_query2430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 22 18
        200 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2180 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1067_1821 :
    rowColumnCheck integerGrams directData pair1067 1821 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1821
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair1821
      18 32 37 45 0
      0 0 0 0
      pair_query1067.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair1821
        1067 1821 34 1 12 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 45 32
        139 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1243 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 37 32
        169 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1251 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 45 18
        169 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2181 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 37 18
        139 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2189 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1067_2004 :
    rowColumnCheck integerGrams directData pair1067 2004 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2004
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair2004
      18 32 44 46 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1067.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair2004
        1067 2004 34 1 12 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 46 32
        137 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1250 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 46 44 32
        171 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1252 ordered_query2980
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 44 46 18
        171 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2188 ordered_query3100
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 44 18
        137 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2190 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1067_2076 :
    rowColumnCheck integerGrams directData pair1067 2076 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair2076
      18 32 47 55 0
      0 0 0 0
      pair_query1067.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair2076
        1067 2076 34 1 12 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 47 55 32
        155 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1253 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 55 47 32
        185 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1261 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 55 18
        185 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3703
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 47 18
        155 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3167
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1067_2189 :
    rowColumnCheck integerGrams directData pair1067 2189 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2189
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair2189
      18 32 54 56 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1067.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair2189
        1067 2189 34 1 12 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 56 32
        153 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 56 54 32
        187 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1262 ordered_query3650
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 54 56 18
        187 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2198 ordered_query3770
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 54 18
        153 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1067_2231 :
    rowColumnCheck integerGrams directData pair1067 2231 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair2231
      18 32 57 65 0
      0 0 0 0
      pair_query1067.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair2231
        1067 2231 34 1 12 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 57 65 32
        154 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1263 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 65 57 32
        184 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1271 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 65 18
        184 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2201 ordered_query4373
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 57 18
        154 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2209 ordered_query3837
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1067_2274 :
    rowColumnCheck integerGrams directData pair1067 2274 = true := by
  apply row_decoded_column integerGrams directData pair1067 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2274
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1067 pair2274
      18 32 64 66 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1067.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1067 pair2274
        1067 2274 34 1 12 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 66 32
        152 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1270 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 66 64 32
        186 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1272 ordered_query4320
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 64 66 18
        186 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2208 ordered_query4440
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 64 18
        152 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2210 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1068_0024 :
    rowColumnCheck integerGrams directData pair1068 24 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0024
    24 pair_query0024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0024
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0024
      18 33 0 24 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1068.permutations pair_query0024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0024
        1068 24 42 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0024
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 24 33
        138 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1206 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 24 0 33
        160 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1230 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 24 18
        160 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2211 ordered_query1626
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 0 18
        138 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2235 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_1068_0089 :
    rowColumnCheck integerGrams directData pair1068 89 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0089
    89 pair_query0089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0089
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0089
      18 33 1 23 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1068.permutations pair_query0089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0089
        1068 89 42 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0089
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 23 33
        130 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 23 1 33
        168 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1229 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 23 18
        168 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query1559
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 1 18
        130 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1068_0157 :
    rowColumnCheck integerGrams directData pair1068 157 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0157
    157 pair_query0157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0157
      18 33 2 26 0
      0 0 0 0
      pair_query1068.permutations pair_query0157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0157
        1068 157 42 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0157
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 26 33
        2 1 12 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 26 2 33
        40 2 26 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1232 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 26 18
        40 2 19 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query1760
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 2 18
        2 1 33 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1068_0220 :
    rowColumnCheck integerGrams directData pair1068 220 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0220
    220 pair_query0220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0220
      18 33 3 25 0
      0 0 0 0
      pair_query1068.permutations pair_query0220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0220
        1068 220 42 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0220
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 25 33
        10 2 18 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 3 33
        32 1 32 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1231 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 25 18
        32 1 13 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 3 18
        10 2 27 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2236 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1068_0347 :
    rowColumnCheck integerGrams directData pair1068 347 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0347
    347 pair_query0347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0347
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0347
      18 33 5 27 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1068.permutations pair_query0347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0347
        1068 347 42 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0347
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 27 33
        134 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1211 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 27 5 33
        172 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1233 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 27 18
        172 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query1827
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 5 18
        134 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1068_0586 :
    rowColumnCheck integerGrams directData pair1068 586 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0586
    586 pair_query0586.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0586
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0586
      18 33 9 28 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1068.permutations pair_query0586.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0586
        1068 586 42 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0586
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 28 33
        198 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1215 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 28 9 33
        236 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1234 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 28 18
        236 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query1894
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 9 18
        198 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2239 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1068_0809 :
    rowColumnCheck integerGrams directData pair1068 809 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0809
    809 pair_query0809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0809
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0809
      18 33 13 29 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1068.permutations pair_query0809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0809
        1068 809 42 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0809
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 13 29 33
        194 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1219 ordered_query1976
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 29 13 33
        232 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1235 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 29 18
        232 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2224 ordered_query1961
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 29 13 18
        194 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2240 ordered_query0889
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1068_0967 :
    rowColumnCheck integerGrams directData pair1068 967 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair0967
    967 pair_query0967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0967
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair0967
      18 33 16 31 0
      0 0 0 0
      pair_query1068.permutations pair_query0967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair0967
        1068 967 42 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0967
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 31 33
        136 1 14 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 31 16 33
        162 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1237 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 31 18
        162 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query2095
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 16 18
        136 1 36 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1068_1016 :
    rowColumnCheck integerGrams directData pair1068 1016 = true := by
  apply row_decoded_column integerGrams directData pair1068 pair1016
    1016 pair_query1016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair1016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1068 pair1016
      18 33 17 30 0
      0 0 0 0
      pair_query1068.permutations pair_query1016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1068 pair1016
        1068 1016 42 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1068 pair_query1016
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 30 33
        128 1 24 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 30 17 33
        170 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1236 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 30 18
        170 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2228 ordered_query2028
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 17 18
        128 1 16 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
