/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch002.coefficient_1157_1250
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1157_1250 :
    rowColumnCheck integerGrams directData pair1157 1250 = true :=
  row_decoded_column integerGrams directData pair1157 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1250 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair1250 20 27 22 29 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1157.permutations
    pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair1250 1157 1250 32 1 14 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1157
    pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 29 27 68 1 24 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1362 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    29 22 27 100 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1369 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 29 20 100 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1831 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 29 22 20 68 1 25 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1838 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_1157_1822 :
    rowColumnCheck integerGrams directData pair1157 1822 = true :=
  row_decoded_column integerGrams directData pair1157 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair1822 20 27 37 46 0 0 0 0 0 pair_query1157.permutations pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair1822 1157 1822 32 1 14 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 37 46 27 7 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1377 ordered_query3109 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 46 37 27 39 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1386 ordered_query2506 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 37 46 20 39 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1846 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 46 37 20 7 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1855 ordered_query2499 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_2003 :
    rowColumnCheck integerGrams directData pair1157 2003 = true :=
  row_decoded_column integerGrams directData pair1157 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2003 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair2003 20 27 44 45 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1157.permutations
    pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair2003 1157 2003 32 1 14 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 45 27 5 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1384 ordered_query3042 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 45 44 27 37 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1385 ordered_query2975
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 44 45 20 37 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1853 ordered_query3035 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 45 44 20 5 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1854
    ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1157_2077 :
    rowColumnCheck integerGrams directData pair1157 2077 = true :=
  row_decoded_column integerGrams directData pair1157 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair2077 20 27 47 56 0 0 0 0 0 pair_query1157.permutations pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair2077 1157 2077 32 1 14 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 47 56 27 23 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query3779 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 47 27 55 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1396 ordered_query3176 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 47 56 20 55 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1856 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 56 47 20 23 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1865 ordered_query3169 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_2188 :
    rowColumnCheck integerGrams directData pair1157 2188 = true :=
  row_decoded_column integerGrams directData pair1157 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2188 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair2188 20 27 54 55 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1157.permutations
    pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair2188 1157 2188 32 1 14 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 55 27 21 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1394 ordered_query3712 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 54 27 53 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1395 ordered_query3645
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 54 55 20 53 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1863 ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 55 54 20 21 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1864
    ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1157_2232 :
    rowColumnCheck integerGrams directData pair1157 2232 = true :=
  row_decoded_column integerGrams directData pair1157 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair2232 20 27 57 66 0 0 0 0 0 pair_query1157.permutations pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair2232 1157 2232 32 1 14 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 57 66 27 22 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query4449 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 66 57 27 54 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1406 ordered_query3846 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 57 66 20 54 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1866 ordered_query4442
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 66 57 20 22 3 5 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1875 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_2273 :
    rowColumnCheck integerGrams directData pair1157 2273 = true :=
  row_decoded_column integerGrams directData pair1157 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair2273 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair2273 20 27 64 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1157.permutations
    pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair2273 1157 2273 32 1 14 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64 65 27 20 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1404 ordered_query4382 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 65 64 27 52 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1405 ordered_query4315
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 64 65 20 52 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1873 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 65 64 20 20 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1874
    ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1158_0036 :
    rowColumnCheck integerGrams directData pair1158 36 = true :=
  row_decoded_column integerGrams directData pair1158 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0036 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1158
    pair0036 20 28 0 36 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1158.permutations pair_query0036.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1158 pair0036 1158 36 96 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0036 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 36 28 6 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1340
    ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 0 28 102 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1376 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 36 20 102 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1876 ordered_query2432
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 0 20 6 2 22 0 28 1 1 12875701554952160401888931520
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1912 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616 (by decide +kernel) )) scalar056_04)

theorem coefficient_1158_0293 :
    rowColumnCheck integerGrams directData pair1158 293 = true :=
  row_decoded_column integerGrams directData pair1158 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1158 pair0293 20 28 4 35 0 0 0 0 0 pair_query1158.permutations pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1158 pair0293 1158 293 96 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 35 28 2 1 14 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 35 4 28 98 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1375 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 35 20 98 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 4 20 2 1 25 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) )) scalar065_10)

theorem coefficient_1158_0534 :
    rowColumnCheck integerGrams directData pair1158 534 = true :=
  row_decoded_column integerGrams directData pair1158 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1158 pair0534 20 28 8 34 0 0 0 0 0 pair_query1158.permutations pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1158 pair0534 1158 534 96 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    8 34 28 66 2 19 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 8 28 34 1 24 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 34 20 34 1 15 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 8 20 66 2 22 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1910 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1158_0756 :
    rowColumnCheck integerGrams directData pair1158 756 = true :=
  row_decoded_column integerGrams directData pair1158 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0756 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair0756 20 28 12 30 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1158.permutations
    pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair0756 1158 756 96 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 30 28 70 2 18 24 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1352 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    30 12 28 38 2 21 9 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1370 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 30 20 38 2 18 24 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1888
    ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 12 20 70 2 21 9 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1906 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) )) scalar056_12)

theorem coefficient_1158_0811 :
    rowColumnCheck integerGrams directData pair1158 811 = true :=
  row_decoded_column integerGrams directData pair1158 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0811 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair0811 20 28 13 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1158.permutations
    pair_query0811.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair0811 1158 811 96 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query0811 holo_map096 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 31 28 78 3 12 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1353 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    31 13 28 46 3 15 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1371 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 31 20 46 3 12 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1889
    ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 13 20 78 3 15 6 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1907 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1158_0865 :
    rowColumnCheck integerGrams directData pair1158 865 = true :=
  row_decoded_column integerGrams directData pair1158 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0865 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair0865 20 28 14 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1158.permutations
    pair_query0865.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair0865 1158 865 96 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query0865 holo_map096 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 32 28 206 3 12 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1354 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    32 14 28 174 3 15 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1372 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 32 20 174 3 12 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1890
    ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 14 20 206 3 15 6 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1908 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1158_0918 :
    rowColumnCheck integerGrams directData pair1158 918 = true :=
  row_decoded_column integerGrams directData pair1158 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0918 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair0918 20 28 15 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1158.permutations
    pair_query0918.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair0918 1158 918 96 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query0918 holo_map096 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 33 28 198 3 12 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1355 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    33 15 28 166 3 15 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1373 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 33 20 166 3 12 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1891
    ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 15 20 198 3 15 6 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1909 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1158_0965 :
    rowColumnCheck integerGrams directData pair1158 965 = true :=
  row_decoded_column integerGrams directData pair1158 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair0965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1158 pair0965 20 28 16 29 0 0 0 0 0 pair_query1158.permutations pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1158 pair0965 1158 965 96 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1158 pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 16 29 28 4 1 14 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 29 16 28 100 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1369 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 29 20 100 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query1963
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 16 20 4 1 25 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1905 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) )) scalar065_10)

theorem coefficient_1158_1158 :
    rowColumnCheck integerGrams directData pair1158 1158 = true :=
  row_decoded_column integerGrams directData pair1158 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1158 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1158
    pair1158 20 28 20 28 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1158.permutations pair_query1158.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1158 pair1158 1158 1158 96 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1158 pair_query1158 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 28 28 0 0 20 28 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28
    20 28 96 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1368 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 28 20 96 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 28 20 20 0 0 28 20 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1896 (by decide +kernel) )) scalar056_15)

theorem coefficient_1158_1203 :
    rowColumnCheck integerGrams directData pair1158 1203 = true :=
  row_decoded_column integerGrams directData pair1158 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1203 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1158 pair1203 20 28 21 27 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1158.permutations
    pair_query1203.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair1203 1158 1203 96 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query1203 holo_map096 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 27 28 64 1 34 35 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1361 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1395 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 21 28 32 1 34 35 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1367 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 27 20 32 1 25 24 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1897 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 21 20 64 1 25 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1903
    ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1024 (by decide +kernel) )) scalar056_11)

theorem coefficient_1158_1244 :
    rowColumnCheck integerGrams directData pair1158 1244 = true :=
  row_decoded_column integerGrams directData pair1158 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1158 pair1244 20 28 22 23 0 0 0 0 0 pair_query1158.permutations pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1158 pair1244 1158 1244 96 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1158 pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 22 23 28 68 1 24 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 22 28 36 2 25 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 23 20 36 2 22 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1898 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 22 20 68 1 15 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1899 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_1158_1981 :
    rowColumnCheck integerGrams directData pair1158 1981 = true :=
  row_decoded_column integerGrams directData pair1158 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair1981 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair1981 20 28 43 46 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1158.permutations
    pair_query1981.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair1981 1158 1981 96 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query1981 holo_map096 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 43 46 28 71 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1383 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    46 43 28 39 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1386 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 43 46 20 39 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1919
    ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 46 43 20 71 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1922 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1158_2176 :
    rowColumnCheck integerGrams directData pair1158 2176 = true :=
  row_decoded_column integerGrams directData pair1158 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair2176 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair2176 20 28 53 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1158.permutations
    pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair2176 1158 2176 96 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 53 56 28 87 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1393 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    56 53 28 55 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1396 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 53 56 20 55 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1929
    ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 56 53 20 87 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1932 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1158_2271 :
    rowColumnCheck integerGrams directData pair1158 2271 = true :=
  row_decoded_column integerGrams directData pair1158 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1158 pair2271 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1158 pair2271 20 28 63 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1158.permutations
    pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData pair1158 pair2271 1158 2271 96 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1158
    pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 63 66 28 86 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1403 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 66 63 28 54 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1406 ordered_query4249 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 63 66 20 54 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1939 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 66 63 20 86 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1942 ordered_query4241
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_1159_0035 :
    rowColumnCheck integerGrams directData pair1159 35 = true :=
  row_decoded_column integerGrams directData pair1159 pair0035 35 pair_query0035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0035 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1159 pair0035 20 29 0 35 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1159.permutations
    pair_query0035.permutations (row_hnum_of_cached_queries integerGrams directData pair1159 pair0035 1159 35 100 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1159
    pair_query0035 holo_map100 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 35 29 6 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1340 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    35 0 29 98 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1375 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 35 20 98 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1943
    ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 0 20 6 2 23 0 28 1 1
    (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1978 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644
    (by decide +kernel) )) scalar056_10)

theorem coefficient_1159_0294 :
    rowColumnCheck integerGrams directData pair1159 294 = true :=
  row_decoded_column integerGrams directData pair1159 pair0294 294 pair_query0294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159 pair0294 20 29 4 36 0 0 0 0 0 pair_query1159.permutations pair_query0294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1159 pair0294 1159 294 100 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0294 holo_map100 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 4 36 29 2 1 14 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 36 4 29 102 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1376 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 36 20 102 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 4 20 2 1 26 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1979 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) )) scalar065_10)

theorem coefficient_1159_0530 :
    rowColumnCheck integerGrams directData pair1159 530 = true :=
  row_decoded_column integerGrams directData pair1159 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0530 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair0530 20 29 8 30 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1159.permutations pair_query0530.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair0530 1159 530 100 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0530 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 30 29 66 2 19 24 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1348 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30 8 29 38 2 21 8 28 (-1)
    1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1370 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 30 20 38 2 19 24 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1951 ordered_query2030
    mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 8 20 66 2 21 8 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1973 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) )) scalar056_00)

theorem coefficient_1159_0589 :
    rowColumnCheck integerGrams directData pair1159 589 = true :=
  row_decoded_column integerGrams directData pair1159 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0589 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair0589 20 29 9 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1159.permutations pair_query0589.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair0589 1159 589 100 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0589 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 31 29 74 3 13 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1349 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 31 9 29 46 3 15 5 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1371 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 31 20 46 3 13 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1952 ordered_query2097
    mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 9 20 74 3 15 5 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1974 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) )) scalar063_01)

theorem coefficient_1159_0647 :
    rowColumnCheck integerGrams directData pair1159 647 = true :=
  row_decoded_column integerGrams directData pair1159 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0647 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair0647 20 29 10 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1159.permutations pair_query0647.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair0647 1159 647 100 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0647 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 32 29 202 3 13 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1350 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32 10 29 174 3 15 5 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1372 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 32 20 174 3 13 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1953 ordered_query2164
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 10 20 202 3 15 5 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1975 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1159_0704 :
    rowColumnCheck integerGrams directData pair1159 704 = true :=
  row_decoded_column integerGrams directData pair1159 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0704 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair0704 20 29 11 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1159.permutations pair_query0704.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair0704 1159 704 100 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0704 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 33 29 194 3 13 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1351 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33 11 29 166 3 15 5 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1373 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 33 20 166 3 13 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1954 ordered_query2231
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 11 20 194 3 15 5 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1976 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1159_0760 :
    rowColumnCheck integerGrams directData pair1159 760 = true :=
  row_decoded_column integerGrams directData pair1159 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159 pair0760 20 29 12 34 0 0 0 0 0 pair_query1159.permutations pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1159 pair0760 1159 760 100 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 12 34 29 70 2 18 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 12 29 34 1 24 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 34 20 34 1 16 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 12 20 70 2 23 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1977 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

theorem coefficient_1159_0964 :
    rowColumnCheck integerGrams directData pair1159 964 = true :=
  row_decoded_column integerGrams directData pair1159 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0964 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159 pair0964 20 29 16 28 0 0 0 0 0 pair_query1159.permutations pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1159 pair0964 1159 964 100 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 16 28 29 4 1 14 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 28 16 29 96 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 28 20 96 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query1896
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 16 20 4 1 35 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1971 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) )) scalar065_10)

theorem coefficient_1159_1159 :
    rowColumnCheck integerGrams directData pair1159 1159 = true :=
  row_decoded_column integerGrams directData pair1159 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1159 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair1159 20 29 20 29 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1159.permutations pair_query1159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair1159 1159 1159 100 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1159 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 29 29 0 0 20 29 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29
    20 29 100 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1369 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 29 20 100 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1963 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 29 20 20 0 0 29 20 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1963 (by decide +kernel) )) scalar056_15)

theorem coefficient_1159_1199 :
    rowColumnCheck integerGrams directData pair1159 1199 = true :=
  row_decoded_column integerGrams directData pair1159 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159 pair1199 20 29 21 23 0 0 0 0 0 pair_query1159.permutations pair_query1199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1159 pair1199 1159 1199 100 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1199 holo_map100 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 21 23 29 64 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 21 29 36 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 23 20 36 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1964 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 21 20 64 1 15 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1966 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1159_1248 :
    rowColumnCheck integerGrams directData pair1159 1248 = true :=
  row_decoded_column integerGrams directData pair1159 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1248 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1159 pair1248 20 29 22 27 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1159.permutations
    pair_query1248.permutations (row_hnum_of_cached_queries integerGrams directData pair1159 pair1248 1159 1248 100 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1159
    pair_query1248 holo_map100 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 27 29 68 1 24 25 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1362 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 22 29 32 1 34 36 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1367 ordered_query1503
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 27 20 32 1 26 24 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1965 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 22 20 68 1 35 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1970
    ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1434 (by decide +kernel) )) scalar056_11)

theorem coefficient_1159_1957 :
    rowColumnCheck integerGrams directData pair1159 1957 = true :=
  row_decoded_column integerGrams directData pair1159 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1957 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair1957 20 29 42 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1159.permutations pair_query1957.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair1957 1159 1957 100 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1957 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 42 46 29 67 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1382 ordered_query3111 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 46 42 29 39 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1386 ordered_query2843 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 42 46 20 39 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1985 ordered_query3102
    mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 46 42 20 67 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1989 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1159_2162 :
    rowColumnCheck integerGrams directData pair1159 2162 = true :=
  row_decoded_column integerGrams directData pair1159 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair2162 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair2162 20 29 52 56 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1159.permutations pair_query2162.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair2162 1159 2162 100 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query2162 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 52 56 29 83 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1392 ordered_query3781 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 56 52 29 55 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1396 ordered_query3513 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 52 56 20 55 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1995 ordered_query3772
    mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 56 52 20 83 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1999 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1159_2267 :
    rowColumnCheck integerGrams directData pair1159 2267 = true :=
  row_decoded_column integerGrams directData pair1159 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair2267 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1159
    pair2267 20 29 62 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1159.permutations pair_query2267.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1159 pair2267 1159 2267 100 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1159 pair_query2267 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 62 66 29 82 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1402 ordered_query4451 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 66
    62 29 54 3 5 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1406 ordered_query4183 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 62 66 20 54 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2005 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 66 62 20 82 3 5 9 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2009 ordered_query4174 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1160_0027 :
    rowColumnCheck integerGrams directData pair1160 27 = true :=
  row_decoded_column integerGrams directData pair1160 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0027 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair0027 20 30 0 27 0 0 0 0 0 pair_query1160.permutations pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair0027 1160 27 38 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    0 27 30 6 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1340 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 0 30 32 1 34 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 27 20 32 1 10 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0424 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 0 20 6 2 24 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2037 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_0281 :
    rowColumnCheck integerGrams directData pair1160 281 = true :=
  row_decoded_column integerGrams directData pair1160 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0281 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair0281 20 30 4 23 0 0 0 0 0 pair_query1160.permutations pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair0281 1160 281 38 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 23 30 2 1 14 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0580 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 4 30 36 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 23 20 36 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2014 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 4 20 2 1 30 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1204 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_0344 :
    rowColumnCheck integerGrams directData pair1160 344 = true :=
  row_decoded_column integerGrams directData pair1160 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0344 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair0344 20 30 5 24 0 0 0 0 0 pair_query1160.permutations pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair0344 1160 344 38 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    5 24 30 10 2 11 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1345 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 24 5 30 44 3 17 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1364 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 24 20 44 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 24 5 20 10 2 24 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query0355 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_0406 :
    rowColumnCheck integerGrams directData pair1160 406 = true :=
  row_decoded_column integerGrams directData pair1160 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0406 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair0406 20 30 6 25 0 0 0 0 0 pair_query1160.permutations pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair0406 1160 406 38 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    6 25 30 138 2 11 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1346 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 25 6 30 172 3 17 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1365 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 25 20 172 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 6 20 138 2 24 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query0422 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_0467 :
    rowColumnCheck integerGrams directData pair1160 467 = true :=
  row_decoded_column integerGrams directData pair1160 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0467 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair0467 20 30 7 26 0 0 0 0 0 pair_query1160.permutations pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair0467 1160 467 38 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    7 26 30 130 2 11 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1347 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 26 7 30 164 3 17 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1366 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 26 20 164 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 7 20 130 2 24 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query0489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_0529 :
    rowColumnCheck integerGrams directData pair1160 529 = true :=
  row_decoded_column integerGrams directData pair1160 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0529 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160
    pair0529 20 30 8 29 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1160.permutations pair_query0529.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1160 pair0529 1160 529 38 2 11 8 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0529 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 29 30 66 2 19 21 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query1348 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 8 30 100 2 26 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1369 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 29 20 100 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2018
    ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 8 20 66 2 24 8 28
    1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2039 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680
    (by decide +kernel) )) scalar056_08)

theorem coefficient_1160_0754 :
    rowColumnCheck integerGrams directData pair1160 754 = true :=
  row_decoded_column integerGrams directData pair1160 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0754 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1160 pair0754 20 30 12 28 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1160.permutations
    pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData pair1160 pair0754 1160 754 38 2 11 9 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1160
    pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 28 30 70 2 18 21 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1352 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    28 12 30 96 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1368 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 28 20 96 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2022 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 28 12 20 70 2 24 9 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2038 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_03)

theorem coefficient_1160_0970 :
    rowColumnCheck integerGrams directData pair1160 970 = true :=
  row_decoded_column integerGrams directData pair1160 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0970 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1160 pair0970 20 30 16 34 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1160.permutations
    pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData pair1160 pair0970 1160 970 38 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1160 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 34 30 4 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1356 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 16 30 34 1 24 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1374 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0980 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 34 20 34 1 30 34 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2026 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 16 20 4 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2044
    ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) )) scalar056_09)

theorem coefficient_1160_1160 :
    rowColumnCheck integerGrams directData pair1160 1160 = true :=
  row_decoded_column integerGrams directData pair1160 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair1160 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1160 pair1160 20 30 20 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1160.permutations
    pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData pair1160 pair1160 1160 1160 38 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1160 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 30 30 0 0 20 30 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1360 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1370 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 20 30 38 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1370 ordered_query1370 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 30 20 38 2 24 24 28 (-1) (-1) 63739462047788371925818057320
    63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2030 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 30 20 20 0 0 30 20 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1360
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2030 (by decide +kernel) )) scalar056_14)

theorem coefficient_1160_1212 :
    rowColumnCheck integerGrams directData pair1160 1212 = true :=
  row_decoded_column integerGrams directData pair1160 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair1212 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair1212 20 30 21 36 0 0 0 0 0 pair_query1160.permutations pair_query1212.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair1212 1160 1212 38 2 11 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query1212 holo_map038 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 20 21 36 30 64 1 34 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 36 21 30 102 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1376 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 36 20 102 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query2432 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 21 20 64 1 6 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2046 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_1256 :
    rowColumnCheck integerGrams directData pair1160 1256 = true :=
  row_decoded_column integerGrams directData pair1160 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair1256 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair1256 20 30 22 35 0 0 0 0 0 pair_query1160.permutations pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair1256 1160 1256 38 2 11 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 20 22 35 30 68 1 24 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 35 22 30 98 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1375 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 35 20 98 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 22 20 68 1 6 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query1494 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0274 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_1931 :
    rowColumnCheck integerGrams directData pair1160 1931 = true :=
  row_decoded_column integerGrams directData pair1160 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair1931 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair1931 20 30 41 45 0 0 0 0 0 pair_query1160.permutations pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair1931 1160 1931 38 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 41 45 30 3 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1381 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 45 41 30 37 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1385 ordered_query2777 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 41 45 20 37 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2051 ordered_query3035
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 41 20 3 2 9 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query2767 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_2146 :
    rowColumnCheck integerGrams directData pair1160 2146 = true :=
  row_decoded_column integerGrams directData pair1160 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair2146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair2146 20 30 51 55 0 0 0 0 0 pair_query1160.permutations pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair2146 1160 2146 38 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 51 55 30 19 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1391 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 51 30 53 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1395 ordered_query3447 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 51 55 20 53 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2061 ordered_query3705
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 55 51 20 19 2 9 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2065 ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )) scalar065_10)

theorem coefficient_1160_2261 :
    rowColumnCheck integerGrams directData pair1160 2261 = true :=
  row_decoded_column integerGrams directData pair1160 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair2261 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1160 pair2261 20 30 61 65 0 0 0 0 0 pair_query1160.permutations pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1160 pair2261 1160 2261 38 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1160 pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 61 65 30 18 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1401 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 65 61 30 52 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1405 ordered_query4117 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 61 65 20 52 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2071 ordered_query4375
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 65 61 20 18 2 9 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2075 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )) scalar065_10)

theorem coefficient_1161_0093 :
    rowColumnCheck integerGrams directData pair1161 93 = true :=
  row_decoded_column integerGrams directData pair1161 pair0093 93 pair_query0093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161 pair0093 20 31 1 27 0 0 0 0 0 pair_query1161.permutations pair_query0093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1161 pair0093 1161 93 46 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1161 pair_query0093 holo_map046 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 1
    27 31 14 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 1 31 32 1 34 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 27 20 32 1 11 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 1 20 14 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2104 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1161_0282 :
    rowColumnCheck integerGrams directData pair1161 282 = true :=
  row_decoded_column integerGrams directData pair1161 pair0282 282 pair_query0282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0282 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161 pair0282 20 31 4 24 0 0 0 0 0 pair_query1161.permutations pair_query0282.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1161 pair0282 1161 282 46 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1161 pair_query0282 holo_map046 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4
    24 31 2 1 14 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 24 4 31 44 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1364 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 24 20 44 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2081 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 4 20 2 1 31 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) )) scalar065_10)

theorem coefficient_1161_0343 :
    rowColumnCheck integerGrams directData pair1161 343 = true :=
  row_decoded_column integerGrams directData pair1161 pair0343 343 pair_query0343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0343 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161 pair0343 20 31 5 23 0 0 0 0 0 pair_query1161.permutations pair_query0343.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1161 pair0343 1161 343 46 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1161 pair_query0343 holo_map046 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5
    23 31 10 2 11 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1345 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 5 31 36 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 23 20 36 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2082 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 5 20 10 2 25 2 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2100 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_1161_0407 :
    rowColumnCheck integerGrams directData pair1161 407 = true :=
  row_decoded_column integerGrams directData pair1161 pair0407 407 pair_query0407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0407 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1161 pair0407 20 31 6 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1161.permutations
    pair_query0407.permutations (row_hnum_of_cached_queries integerGrams directData pair1161 pair0407 1161 407 46 3 8 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1161
    pair_query0407 holo_map046 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 26 31 138 2 11 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1346 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    26 6 31 164 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1366 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 26 20 164 3 10 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2083 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    26 6 20 138 2 26 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2103 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0730 (by decide +kernel) )) scalar056_02)

theorem coefficient_1161_0466 :
    rowColumnCheck integerGrams directData pair1161 466 = true :=
  row_decoded_column integerGrams directData pair1161 pair0466 466 pair_query0466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0466 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161
    pair0466 20 31 7 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1161.permutations pair_query0466.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1161 pair0466 1161 466 46 3 8 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1161 pair_query0466 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 25 31 130 2 11 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1347 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 7 31 172 3 17 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1365 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 25 20 172 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2084 ordered_query1695
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 7 20 130 2 27 2 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2102 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) )) scalar056_06)

theorem coefficient_1161_0587 :
    rowColumnCheck integerGrams directData pair1161 587 = true :=
  row_decoded_column integerGrams directData pair1161 pair0587 587 pair_query0587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0587 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161
    pair0587 20 31 9 29 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1161.permutations pair_query0587.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1161 pair0587 1161 587 46 3 8 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1161 pair_query0587 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 29 31 74 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1349 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 9 31 100 2 26 2 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1369 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 29 20 100 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2086
    ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 9 20 74 3 16 5 18
    1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2106 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1161_0808 :
    rowColumnCheck integerGrams directData pair1161 808 = true :=
  row_decoded_column integerGrams directData pair1161 pair0808 808 pair_query0808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair0808 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1161 pair0808 20 31 13 28 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1161.permutations
    pair_query0808.permutations (row_hnum_of_cached_queries integerGrams directData pair1161 pair0808 1161 808 46 3 8 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1161
    pair_query0808 holo_map046 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 28 31 78 3 12 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1353 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    28 13 31 96 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1368 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 28 20 96 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 28 13 20 78 3 16 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2105 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_1161_1020 :
    rowColumnCheck integerGrams directData pair1161 1020 = true :=
  row_decoded_column integerGrams directData pair1161 pair1020 1020 pair_query1020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair1020 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161
    pair1020 20 31 17 34 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1161.permutations pair_query1020.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1161 pair1020 1161 1020 46 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1161 pair_query1020
    holo_map046 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 34 31 12 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1357 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    34 17 31 34 1 24 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1374 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0981 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 34 20 34 1 31 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2094 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 34 17 20 12 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2111 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) )) scalar056_07)

theorem coefficient_1161_1161 :
    rowColumnCheck integerGrams directData pair1161 1161 = true :=
  row_decoded_column integerGrams directData pair1161 pair1161 1161 pair_query1161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1161 pair1161 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1161
    pair1161 20 31 20 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1161.permutations pair_query1161.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1161 pair1161 1161 1161 46 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1161 pair_query1161 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 31 31 0 0 20 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 31
    20 31 46 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1371 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 31 20 46 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2097
    ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 20 20 0 0 31 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2097 (by decide +kernel) )) scalar056_13)

theorem coefficient_1162_0158 :
    rowColumnCheck integerGrams directData pair1162 158 = true :=
  row_decoded_column integerGrams directData pair1162 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162 pair0158 20 32 2 27 0 0 0 0 0 pair_query1162.permutations pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1162 pair0158 1162 158 174 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1162 pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    2 27 32 142 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 2 32 32 1 34 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 27 20 32 1 12 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0504 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 2 20 142 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2171 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1162_0283 :
    rowColumnCheck integerGrams directData pair1162 283 = true :=
  row_decoded_column integerGrams directData pair1162 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162 pair0283 20 32 4 25 0 0 0 0 0 pair_query1162.permutations pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1162 pair0283 1162 283 174 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1162 pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 25 32 2 1 14 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 25 4 32 172 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1365 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 25 20 172 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 4 20 2 1 32 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) )) scalar065_10)

theorem coefficient_1162_0346 :
    rowColumnCheck integerGrams directData pair1162 346 = true :=
  row_decoded_column integerGrams directData pair1162 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0346 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162
    pair0346 20 32 5 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1162.permutations pair_query0346.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1162 pair0346 1162 346 174 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1162 pair_query0346
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 26 32 10 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1345 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 5 32 164 3 17 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1366 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 26 20 164 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2149 ordered_query1762
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 5 20 10 2 26 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2170 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) )) scalar056_06)

theorem coefficient_1162_0404 :
    rowColumnCheck integerGrams directData pair1162 404 = true :=
  row_decoded_column integerGrams directData pair1162 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162 pair0404 20 32 6 23 0 0 0 0 0 pair_query1162.permutations pair_query0404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1162 pair0404 1162 404 174 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1162 pair_query0404 holo_map174 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    6 23 32 138 2 11 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1346 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 6 32 36 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 23 20 36 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2150 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 6 20 138 2 25 2 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2167 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_1162_0465 :
    rowColumnCheck integerGrams directData pair1162 465 = true :=
  row_decoded_column integerGrams directData pair1162 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0465 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1162 pair0465 20 32 7 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1162.permutations
    pair_query0465.permutations (row_hnum_of_cached_queries integerGrams directData pair1162 pair0465 1162 465 174 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1162
    pair_query0465 holo_map174 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 24 32 130 2 11 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1347 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    24 7 32 44 3 17 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1364 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 24 20 44 3 9 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2151
    ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 7 20 130 2 26 2 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2168 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1162_0644 :
    rowColumnCheck integerGrams directData pair1162 644 = true :=
  row_decoded_column integerGrams directData pair1162 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0644 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162
    pair0644 20 32 10 29 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1162.permutations pair_query0644.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1162 pair0644 1162 644 174 3 8 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1162 pair_query0644 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 29 32 202 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1350 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 10 32 100 2 26 3 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1369 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 29 20 100 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2154
    ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 10 20 202 3 16 5
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2173 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1162_0861 :
    rowColumnCheck integerGrams directData pair1162 861 = true :=
  row_decoded_column integerGrams directData pair1162 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair0861 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1162 pair0861 20 32 14 28 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1162.permutations
    pair_query0861.permutations (row_hnum_of_cached_queries integerGrams directData pair1162 pair0861 1162 861 174 3 8 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1162
    pair_query0861 holo_map174 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 28 32 206 3 12 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1354 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    28 14 32 96 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1368 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 28 20 96 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2158 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 28 14 20 206 3 16 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2172 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_1162_1069 :
    rowColumnCheck integerGrams directData pair1162 1069 = true :=
  row_decoded_column integerGrams directData pair1162 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair1069 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162
    pair1069 20 32 18 34 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1162.permutations pair_query1069.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1162 pair1069 1162 1069 174 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1162 pair_query1069
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 34 32 140 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1358 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    34 18 32 34 1 24 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1374 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0982 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 34 20 34 1 32 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2162 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 34 18 20 140 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2178 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) )) scalar056_07)

theorem coefficient_1162_1162 :
    rowColumnCheck integerGrams directData pair1162 1162 = true :=
  row_decoded_column integerGrams directData pair1162 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1162 pair1162 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1162
    pair1162 20 32 20 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1162.permutations pair_query1162.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1162 pair1162 1162 1162 174 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1162 pair_query1162 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 32 32 0 0 20 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32
    20 32 174 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1372 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 32 20 174 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2164
    ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 20 20 0 0 32 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2164 (by decide +kernel) )) scalar056_13)

theorem coefficient_1163_0222 :
    rowColumnCheck integerGrams directData pair1163 222 = true :=
  row_decoded_column integerGrams directData pair1163 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163 pair0222 20 33 3 27 0 0 0 0 0 pair_query1163.permutations pair_query0222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1163 pair0222 1163 222 166 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1163 pair_query0222 holo_map166 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    3 27 33 134 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 3 33 32 1 34 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 27 20 32 1 13 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 3 20 134 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2238 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1163_0284 :
    rowColumnCheck integerGrams directData pair1163 284 = true :=
  row_decoded_column integerGrams directData pair1163 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0284 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163 pair0284 20 33 4 26 0 0 0 0 0 pair_query1163.permutations pair_query0284.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1163 pair0284 1163 284 166 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1163 pair_query0284 holo_map166 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 26 33 2 1 14 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 26 4 33 164 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1366 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 26 20 164 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2215 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 4 20 2 1 33 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2237 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )) scalar065_10)

theorem coefficient_1163_0345 :
    rowColumnCheck integerGrams directData pair1163 345 = true :=
  row_decoded_column integerGrams directData pair1163 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0345 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1163 pair0345 20 33 5 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1163.permutations
    pair_query0345.permutations (row_hnum_of_cached_queries integerGrams directData pair1163 pair0345 1163 345 166 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1163
    pair_query0345 holo_map166 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 25 33 10 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1345 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    25 5 33 172 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1365 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 25 20 172 3 10 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2216 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    25 5 20 10 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2236 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0758 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
