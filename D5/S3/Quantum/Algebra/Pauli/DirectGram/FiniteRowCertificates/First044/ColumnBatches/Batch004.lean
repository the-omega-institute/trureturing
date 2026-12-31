/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch004.coefficient_2022_1947
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2022_1947 :
    rowColumnCheck integerGrams directData pair2022 1947 = true :=
  row_decoded_column integerGrams directData pair2022 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2022 pair1947 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2022 pair1947 44 64 41 61 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2022.permutations
    pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData pair2022 pair1947 2022 1947 17 1 17 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2022 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 61 64 6 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2989 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 61 41 64 23 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3009 ordered_query2811 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 61 44 23 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4329 ordered_query4131 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 61 41 44 6 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4349 ordered_query2791 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2022_1973 :
    rowColumnCheck integerGrams directData pair2022 1973 = true :=
  row_decoded_column integerGrams directData pair2022 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2022 pair1973 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2022 pair1973 44 64 42 62 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2022.permutations
    pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData pair2022 pair1973 2022 1973 17 1 17 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2022 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 62 64 70 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2990 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 62 42 64 87 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3010 ordered_query2878 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 42 62 44 87 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4330 ordered_query4198 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 62 42 44 70 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4350 ordered_query2858 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2022_1998 :
    rowColumnCheck integerGrams directData pair2022 1998 = true :=
  row_decoded_column integerGrams directData pair2022 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2022 pair1998 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2022 pair1998 44 64 43 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2022.permutations
    pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData pair2022 pair1998 2022 1998 17 1 17 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2022 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 63 64 66 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2991 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 63 43 64 83 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3011 ordered_query2945 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 43 63 44 83 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4331 ordered_query4265 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 63 43 44 66 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4351 ordered_query2925 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2022_2022 :
    rowColumnCheck integerGrams directData pair2022 2022 = true :=
  row_decoded_column integerGrams directData pair2022 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2022 pair2022 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2022
    pair2022 44 64 44 64 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2022.permutations pair_query2022.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2022 pair2022 2022 2022 17 1 17 17 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2022 pair_query2022 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 64 64 0 0 44 64 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query2992 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64
    44 64 17 1 27 27 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3012 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 64 44 17 1 37 37 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query4332 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1517 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 64 44 44 0 0 64 44 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4352 ordered_query2992 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4332 (by decide +kernel) )) scalar065_14)

theorem coefficient_2022_2045 :
    rowColumnCheck integerGrams directData pair2022 2045 = true :=
  row_decoded_column integerGrams directData pair2022 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2022 pair2045 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2022 pair2045 44 64 45 65 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2022.permutations
    pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData pair2022 pair2045 2022 2045 17 1 17 18 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2022
    pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 65 64 32 1 37 29 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query2993 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1509 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 65 45 64 49 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3013 ordered_query3079 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 65 44 49 2 27 26 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4333 ordered_query4399 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 65 45 44 32 1 39 27 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4353 ordered_query3059
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1587 (by decide +kernel) )) scalar065_13)

theorem coefficient_2022_2067 :
    rowColumnCheck integerGrams directData pair2022 2067 = true :=
  row_decoded_column integerGrams directData pair2022 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2022 pair2067 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2022 pair2067 44 64 46 66 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2022.permutations
    pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData pair2022 pair2067 2022 2067 17 1 17 19 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2022
    pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 66 64 34 1 27 39 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1119 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 66 46 64 51 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3014 ordered_query3146 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 46 66 44 51 2 26 27 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4334 ordered_query4466 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 66 46 44 34 1 29 37 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4354 ordered_query3126
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1197 (by decide +kernel) )) scalar065_13)

theorem coefficient_2023_0056 :
    rowColumnCheck integerGrams directData pair2023 56 = true :=
  row_decoded_column integerGrams directData pair2023 pair0056 56 pair_query0056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair0056 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2023 pair0056 44 65 0 56 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query2023.permutations
    pair_query0056.permutations (row_hnum_of_cached_queries integerGrams directData pair2023 pair0056 2023 56 49 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query2023
    pair_query0056 holo_map049 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 0 56 65 3 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2948 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 56 0 65 50 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query3004 ordered_query0065 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 56 44 50 2 17 23 28 1 1 (-12875701554952160401888931520)
    (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4355 ordered_query3796 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 56 0 44 3 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4411 ordered_query0044
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_2023_0991 :
    rowColumnCheck integerGrams directData pair2023 991 = true :=
  row_decoded_column integerGrams directData pair2023 pair0991 991 pair_query0991.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair0991 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023 pair0991 44 65 16 55 0 0 0 0 0 pair_query2023.permutations pair_query0991.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2023 pair0991 2023 991 49 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query0991 holo_map049 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    16 55 65 1 1 17 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2964 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0708 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 55 16 65 48 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3003 ordered_query1137 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 55 44 48 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4371 ordered_query3729
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 16 44 1 1 38 7 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4410 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1527 (by decide +kernel) )) scalar065_10)

theorem coefficient_2023_1319 :
    rowColumnCheck integerGrams directData pair2023 1319 = true :=
  row_decoded_column integerGrams directData pair2023 pair1319 1319 pair_query1319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1319 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023 pair1319 44 65 23 54 0 0 0 0 0 pair_query2023.permutations pair_query1319.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2023 pair1319 2023 1319 49 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1319 holo_map049 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    44 23 54 65 33 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2971 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 23 65 16 1 37 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query1606 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 54 44 16 1 18 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query4378 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 54
    23 44 33 2 26 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4409 ordered_query1585 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2023_1592 :
    rowColumnCheck integerGrams directData pair2023 1592 = true :=
  row_decoded_column integerGrams directData pair2023 pair1592 1592 pair_query1592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1592 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1592 44 65 30 47 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query2023.permutations pair_query1592.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1592 2023 1592 49 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1592 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 30 47 65 35 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query2978 ordered_query3214 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 47
    30 65 18 2 25 9 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2995 ordered_query2075 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 47 44 18 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423
    IntegerQuarticData.mixed2 ordered_query4385 ordered_query3193 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 47 30 44 35 2 25 9 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4402 ordered_query2054 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_00)

theorem coefficient_2023_1629 :
    rowColumnCheck integerGrams directData pair2023 1629 = true :=
  row_decoded_column integerGrams directData pair2023 pair1629 1629 pair_query1629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1629 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1629 44 65 31 48 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2023.permutations pair_query1629.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1629 2023 1629 49 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1629 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 31 48 65 43 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2979 ordered_query3281 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 48 31 65 26 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2996 ordered_query2142 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 31 48 44 26 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4386
    ordered_query3260 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 48 31 44 43 3 17 6 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4403 ordered_query2121 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2023_1665 :
    rowColumnCheck integerGrams directData pair2023 1665 = true :=
  row_decoded_column integerGrams directData pair2023 pair1665 1665 pair_query1665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1665 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1665 44 65 32 49 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2023.permutations pair_query1665.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1665 2023 1665 49 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1665 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 32 49 65 171 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2980 ordered_query3348 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 49 32 65 154 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2997 ordered_query2209 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 32 49 44 154 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4387
    ordered_query3327 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 49 32 44 171 3 17 6
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4404 ordered_query2188 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2023_1700 :
    rowColumnCheck integerGrams directData pair2023 1700 = true :=
  row_decoded_column integerGrams directData pair2023 pair1700 1700 pair_query1700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1700 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1700 44 65 33 50 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2023.permutations pair_query1700.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1700 2023 1700 49 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1700 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 33 50 65 163 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2981 ordered_query3415 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 50 33 65 146 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2998 ordered_query2276 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 33 50 44 146 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4388
    ordered_query3394 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 50 33 44 163 3 17 6
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4405 ordered_query2255 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2023_1734 :
    rowColumnCheck integerGrams directData pair2023 1734 = true :=
  row_decoded_column integerGrams directData pair2023 pair1734 1734 pair_query1734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1734 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1734 44 65 34 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2023.permutations pair_query1734.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1734 2023 1734 49 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1734 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 34 51 65 39 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2982 ordered_query3482 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 51 34 65 22 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2999 ordered_query2343 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 34 51 44 22 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4389
    ordered_query3461 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 51 34 44 39 3 17 6 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4406 ordered_query2322 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2023_1767 :
    rowColumnCheck integerGrams directData pair2023 1767 = true :=
  row_decoded_column integerGrams directData pair2023 pair1767 1767 pair_query1767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1767 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1767 44 65 35 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2023.permutations pair_query1767.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1767 2023 1767 49 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1767 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 35 52 65 103 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2983 ordered_query3549 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 52 35 65 86 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3000 ordered_query2410 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 35 52 44 86 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4390
    ordered_query3528 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 52 35 44 103 3 17 6
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4407 ordered_query2389 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2023_1799 :
    rowColumnCheck integerGrams directData pair2023 1799 = true :=
  row_decoded_column integerGrams directData pair2023 pair1799 1799 pair_query1799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1799 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair1799 44 65 36 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2023.permutations pair_query1799.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair1799 2023 1799 49 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1799 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 36 53 65 99 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2984 ordered_query3616 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 53 36 65 82 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3001 ordered_query2477 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 36 53 44 82 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4391
    ordered_query3595 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 53 36 44 99 3 17 6 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4408 ordered_query2456 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2023_1842 :
    rowColumnCheck integerGrams directData pair2023 1842 = true :=
  row_decoded_column integerGrams directData pair2023 pair1842 1842 pair_query1842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair1842 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023 pair1842 44 65 37 66 0 0 0 0 0 pair_query2023.permutations pair_query1842.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2023 pair1842 2023 1842 49 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query1842 holo_map049 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    44 37 66 65 2 1 17 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2985 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0719 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 66 37 65 51 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3014 ordered_query2544 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 66 44 51 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4392 ordered_query4466
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 37 44 2 1 29 7 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1167 (by decide +kernel) )) scalar065_10)

theorem coefficient_2023_2023 :
    rowColumnCheck integerGrams directData pair2023 2023 = true :=
  row_decoded_column integerGrams directData pair2023 pair2023 2023 pair_query2023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair2023 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023
    pair2023 44 65 44 65 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2023.permutations pair_query2023.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2023 pair2023 2023 2023 49 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query2023 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 65 65 0 0 44 65 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query2992 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 65
    44 65 49 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3013 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 65 44 49 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query4399 ordered_query4399 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 65 44 44 0 0 65 44 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4420 ordered_query2992 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4399 (by decide +kernel) )) scalar056_15)

theorem coefficient_2023_2044 :
    rowColumnCheck integerGrams directData pair2023 2044 = true :=
  row_decoded_column integerGrams directData pair2023 pair2044 2044 pair_query2044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair2044 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2023 pair2044 44 65 45 64 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2023.permutations
    pair_query2044.permutations (row_hnum_of_cached_queries integerGrams directData pair2023 pair2044 2023 2044 49 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query2023
    pair_query2044 holo_map049 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 64 65 32 1 37 39 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2993 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 64 45 65 17 1 27 28 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3012 ordered_query3080
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 64 44 17 1 38 37 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4400 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 45 44 32 1 29 27 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4419
    ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1187 (by decide +kernel) )) scalar056_11)

theorem coefficient_2023_2058 :
    rowColumnCheck integerGrams directData pair2023 2058 = true :=
  row_decoded_column integerGrams directData pair2023 pair2058 2058 pair_query2058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2023 pair2058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2023 pair2058 44 65 46 57 0 0 0 0 0 pair_query2023.permutations pair_query2058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2023 pair2058 2023 2058 49 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2023 pair_query2058 holo_map049 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    44 46 57 65 34 1 27 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2994 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 57 46 65 19 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3005 ordered_query3147 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 46 57 44 19 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4401 ordered_query3863 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57
    46 44 34 1 19 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4412 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0797 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2024_0055 :
    rowColumnCheck integerGrams directData pair2024 55 = true :=
  row_decoded_column integerGrams directData pair2024 pair0055 55 pair_query0055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair0055 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2024
    pair0055 44 66 0 55 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query2024.permutations pair_query0055.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2024 pair0055 2024 55 51 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query2024 pair_query0055 holo_map051 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 0 55 66 3 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2948
    ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 55 0 66 48 2 27 0 28
    1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3003 ordered_query0066 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 55 44 48 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4422
    ordered_query3729 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 55 0 44 3 2 27 0 28 1
    1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4477 ordered_query0044 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) )) scalar056_04)

theorem coefficient_2024_0992 :
    rowColumnCheck integerGrams directData pair2024 992 = true :=
  row_decoded_column integerGrams directData pair2024 pair0992 992 pair_query0992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair0992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2024 pair0992 44 66 16 56 0 0 0 0 0 pair_query2024.permutations pair_query0992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2024 pair0992 2024 992 51 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2024 pair_query0992 holo_map051 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    16 56 66 1 1 17 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2964 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0709 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 56 16 66 50 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3004 ordered_query1138 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 16 56 44 50 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4438 ordered_query3796
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 16 44 1 1 39 7 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1567 (by decide +kernel) )) scalar065_10)

theorem coefficient_2024_1312 :
    rowColumnCheck integerGrams directData pair2024 1312 = true :=
  row_decoded_column integerGrams directData pair2024 pair1312 1312 pair_query1312.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1312 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1312 44 66 23 47 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query2024.permutations
    pair_query1312.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1312 2024 1312 51 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1312 holo_map051 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 23 47 66 33 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2971 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 47 23 66 18 2 25 8 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2995 ordered_query1607 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 23 47 44 18 2 19 20 28 1 (-1) 36054716399599463140659507423
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4445 ordered_query3193 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 47 23 44 33 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4469 ordered_query1585
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_2024_1356 :
    rowColumnCheck integerGrams directData pair2024 1356 = true :=
  row_decoded_column integerGrams directData pair2024 pair1356 1356 pair_query1356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1356 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1356 44 66 24 48 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2024.permutations
    pair_query1356.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1356 2024 1356 51 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1356 holo_map051 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 24 48 66 41 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2972 ordered_query3282 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 48 24 66 26 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2996 ordered_query1674 First066Data.first066_mixed_map026
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 24 48 44 26 3 13 14 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4446 ordered_query3260 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 48 24 44 41 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4470 ordered_query1652
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2024_1399 :
    rowColumnCheck integerGrams directData pair2024 1399 = true :=
  row_decoded_column integerGrams directData pair2024 pair1399 1399 pair_query1399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1399 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1399 44 66 25 49 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2024.permutations
    pair_query1399.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1399 2024 1399 51 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1399 holo_map051 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 25 49 66 169 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2973 ordered_query3349 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 49 25 66 154 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2997 ordered_query1741 First066Data.first066_mixed_map154
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 25 49 44 154 3 13 14 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4447 ordered_query3327 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 49 25 44 169 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4471 ordered_query1719
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2024_1441 :
    rowColumnCheck integerGrams directData pair2024 1441 = true :=
  row_decoded_column integerGrams directData pair2024 pair1441 1441 pair_query1441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1441 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1441 44 66 26 50 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2024.permutations
    pair_query1441.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1441 2024 1441 51 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1441 holo_map051 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 26 50 66 161 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2974 ordered_query3416 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 50 26 66 146 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2998 ordered_query1808 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 26 50 44 146 3 13 14 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4448 ordered_query3394 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 50 26 44 161 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4472 ordered_query1786
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2024_1482 :
    rowColumnCheck integerGrams directData pair2024 1482 = true :=
  row_decoded_column integerGrams directData pair2024 pair1482 1482 pair_query1482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1482 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1482 44 66 27 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2024.permutations
    pair_query1482.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1482 2024 1482 51 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1482 holo_map051 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 27 51 66 37 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2975 ordered_query3483 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 51 27 66 22 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2999 ordered_query1875 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 27 51 44 22 3 13 14 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4449 ordered_query3461 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 51 27 44 37 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4473 ordered_query1853
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2024_1522 :
    rowColumnCheck integerGrams directData pair2024 1522 = true :=
  row_decoded_column integerGrams directData pair2024 pair1522 1522 pair_query1522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1522 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1522 44 66 28 52 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2024.permutations
    pair_query1522.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1522 2024 1522 51 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1522 holo_map051 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 28 52 66 101 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2976 ordered_query3550 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 52 28 66 86 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3000 ordered_query1942 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 28 52 44 86 3 13 14 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4450 ordered_query3528 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 52 28 44 101 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4474 ordered_query1920
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2024_1561 :
    rowColumnCheck integerGrams directData pair2024 1561 = true :=
  row_decoded_column integerGrams directData pair2024 pair1561 1561 pair_query1561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1561 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2024 pair1561 44 66 29 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2024.permutations
    pair_query1561.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair1561 2024 1561 51 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query1561 holo_map051 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 29 53 66 97 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2977 ordered_query3617 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 53 29 66 82 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3001 ordered_query2009 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 29 53 44 82 3 13 14 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4451 ordered_query3595 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 53 29 44 97 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4475 ordered_query1987
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2024_1599 :
    rowColumnCheck integerGrams directData pair2024 1599 = true :=
  row_decoded_column integerGrams directData pair2024 pair1599 1599 pair_query1599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1599 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2024 pair1599 44 66 30 54 0 0 0 0 0 pair_query2024.permutations pair_query1599.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2024 pair1599 2024 1599 51 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2024 pair_query1599 holo_map051 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    44 30 54 66 35 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2978 ordered_query3684 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 30 66 16 1 37 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query2076 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 54 44 16 1 19 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query4452 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0787 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 54
    30 44 35 2 27 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4476 ordered_query2054 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2024_1841 :
    rowColumnCheck integerGrams directData pair2024 1841 = true :=
  row_decoded_column integerGrams directData pair2024 pair1841 1841 pair_query1841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair1841 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2024 pair1841 44 66 37 65 0 0 0 0 0 pair_query2024.permutations pair_query1841.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2024 pair1841 2024 1841 51 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2024 pair_query1841 holo_map051 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    44 37 65 66 2 1 17 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2985 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0709 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 65 37 66 49 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3013 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 65 44 49 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4459 ordered_query4399
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 65 37 44 2 1 39 7 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4487 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1567 (by decide +kernel) )) scalar065_10)

theorem coefficient_2024_2024 :
    rowColumnCheck integerGrams directData pair2024 2024 = true :=
  row_decoded_column integerGrams directData pair2024 pair2024 2024 pair_query2024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair2024 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2024
    pair2024 44 66 44 66 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2024.permutations pair_query2024.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2024 pair2024 2024 2024 51 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2024 pair_query2024 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 66 66 0 0 44 66 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query2992 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 66
    44 66 51 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3014 ordered_query3014 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 44 66 44 51 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query4466 ordered_query4466 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 44 44 0 0 66 44 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4488 ordered_query2992 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4466 (by decide +kernel) )) scalar056_15)

theorem coefficient_2024_2037 :
    rowColumnCheck integerGrams directData pair2024 2037 = true :=
  row_decoded_column integerGrams directData pair2024 pair2037 2037 pair_query2037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair2037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2024 pair2037 44 66 45 57 0 0 0 0 0 pair_query2024.permutations pair_query2037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2024 pair2037 2024 2037 51 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2024 pair_query2037 holo_map051 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    44 45 57 66 32 1 37 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1489
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 57 45 66 19 2 21 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3005 ordered_query3081 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 45 57 44 19 2 27 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4467 ordered_query3863 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 57
    45 44 32 1 19 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4479 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0787 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2024_2065 :
    rowColumnCheck integerGrams directData pair2024 2065 = true :=
  row_decoded_column integerGrams directData pair2024 pair2065 2065 pair_query2065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2024 pair2065 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2024 pair2065 44 66 46 64 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2024.permutations
    pair_query2065.permutations (row_hnum_of_cached_queries integerGrams directData pair2024 pair2065 2024 2065 51 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query2024
    pair_query2065 holo_map051 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 64 66 34 1 27 29 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2994 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 64 46 66 17 1 27 29 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3012 ordered_query3148
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 64 44 17 1 39 37 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4468 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 46 44 34 1 39 37 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4486
    ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1597 (by decide +kernel) )) scalar056_11)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
