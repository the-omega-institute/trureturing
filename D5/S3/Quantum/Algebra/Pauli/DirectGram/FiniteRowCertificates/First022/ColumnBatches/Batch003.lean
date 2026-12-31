/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch003.coefficient_1257_0528
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1257_0528 :
    rowColumnCheck integerGrams directData pair1257 528 = true :=
  row_decoded_column integerGrams directData pair1257 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0528 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0528 22 36 8 28 0 0 0 0 0 pair_query1257.permutations pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0528 1257 528 34 1 16 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0325 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    8 28 36 6 2 19 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 28 8 36 36 2 27 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1502 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 28 22 36 2 19 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query1898
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 8 22 6 2 27 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2440 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_0755 :
    rowColumnCheck integerGrams directData pair1257 755 = true :=
  row_decoded_column integerGrams directData pair1257 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0755 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0755 22 36 12 29 0 0 0 0 0 pair_query1257.permutations pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0755 1257 755 34 1 16 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 29 36 2 1 16 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0666 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 12 36 32 1 36 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 29 22 32 1 16 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2424 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 12 22 2 1 36 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1446 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_0966 :
    rowColumnCheck integerGrams directData pair1257 966 = true :=
  row_decoded_column integerGrams directData pair1257 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0966 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair0966 22 36 16 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1257.permutations
    pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair0966 1257 966 34 1 16 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 30 36 64 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1490 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 16 36 98 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1504 ordered_query1108 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 30 22 98 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2428 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 30 16 22 64 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2442 ordered_query1094 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1257_1017 :
    rowColumnCheck integerGrams directData pair1257 1017 = true :=
  row_decoded_column integerGrams directData pair1257 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1017 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair1017 22 36 17 31 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1257.permutations
    pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair1017 1257 1017 34 1 16 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 31 36 72 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1491 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 31 17 36 106 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1505 ordered_query1175 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 31 22 106 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2429 ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 31 17 22 72 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2443 ordered_query1161 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1257_1067 :
    rowColumnCheck integerGrams directData pair1257 1067 = true :=
  row_decoded_column integerGrams directData pair1257 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1067 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair1067 22 36 18 32 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1257.permutations
    pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair1067 1257 1067 34 1 16 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 32 36 200 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1492 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 32 18 36 234 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1506 ordered_query1242 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 32 22 234 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2430 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 32 18 22 200 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2444 ordered_query1228 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1257_1116 :
    rowColumnCheck integerGrams directData pair1257 1116 = true :=
  row_decoded_column integerGrams directData pair1257 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1116 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair1116 22 36 19 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1257.permutations
    pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair1116 1257 1116 34 1 16 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 33 36 192 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1493 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 33 19 36 226 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1507 ordered_query1309 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 33 22 226 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2431 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 33 19 22 192 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2445 ordered_query1295 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1257_1164 :
    rowColumnCheck integerGrams directData pair1257 1164 = true :=
  row_decoded_column integerGrams directData pair1257 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1164 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair1164 22 36 20 34 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1257.permutations
    pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair1164 1257 1164 34 1 16 14 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1257
    pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 34 36 68 1 34 26 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1494 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    34 20 36 102 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1508 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 34 22 102 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2432
    ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 20 22 68 1 36 24 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2446 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1464
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1257_1211 :
    rowColumnCheck integerGrams directData pair1257 1211 = true :=
  row_decoded_column integerGrams directData pair1257 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1211 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair1211 22 36 21 35 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1257.permutations
    pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair1211 1257 1211 34 1 16 15 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1257
    pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 35 36 4 1 34 26 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1495 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    35 21 36 38 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1509 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 35 22 38 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2433 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    35 21 22 4 1 36 24 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2447 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1464 (by decide +kernel) )) scalar065_13)

theorem coefficient_1257_1257 :
    rowColumnCheck integerGrams directData pair1257 1257 = true :=
  row_decoded_column integerGrams directData pair1257 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1257 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257
    pair1257 22 36 22 36 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1257.permutations pair_query1257.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1257 pair1257 1257 1257 34 1 16 16 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query1257 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 36 36 0 0 22 36 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36
    22 36 34 1 26 26 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1510 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 36 22 34 1 36 36 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2434 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1476 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 36 22 22 0 0 36 22 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2448 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2434 (by decide +kernel) )) scalar065_14)

theorem coefficient_1257_1821 :
    rowColumnCheck integerGrams directData pair1257 1821 = true :=
  row_decoded_column integerGrams directData pair1257 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair1821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair1821 22 36 37 45 0 0 0 0 0 pair_query1257.permutations pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair1821 1257 1821 34 1 16 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 37 45 36 67 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query3051 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 45 37 36 97 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1519 ordered_query2515 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 37 45 22 97 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2449 ordered_query3037
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 45 37 22 67 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2457 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_2004 :
    rowColumnCheck integerGrams directData pair1257 2004 = true :=
  row_decoded_column integerGrams directData pair1257 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair2004 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair2004 22 36 44 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1257.permutations
    pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair2004 1257 2004 34 1 16 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0337 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 46 36 65 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1518 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 46 44 36 99 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1520 ordered_query2984 mixed_map099
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 44 46 22 99 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2456 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 46 44 22 65 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2458 ordered_query2970 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1257_2076 :
    rowColumnCheck integerGrams directData pair1257 2076 = true :=
  row_decoded_column integerGrams directData pair1257 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair2076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair2076 22 36 47 55 0 0 0 0 0 pair_query1257.permutations pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair2076 1257 2076 34 1 16 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 47 55 36 83 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1521 ordered_query3721 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 55 47 36 113 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1529 ordered_query3185 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 47 55 22 113 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2459 ordered_query3707
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 55 47 22 83 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2467 ordered_query3171 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_2189 :
    rowColumnCheck integerGrams directData pair1257 2189 = true :=
  row_decoded_column integerGrams directData pair1257 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair2189 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair2189 22 36 54 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1257.permutations
    pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair2189 1257 2189 34 1 16 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0338 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 56 36 81 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1528 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 56 54 36 115 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1530 ordered_query3654 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 54 56 22 115 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2466 ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 56 54 22 81 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2468 ordered_query3640 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1257_2231 :
    rowColumnCheck integerGrams directData pair1257 2231 = true :=
  row_decoded_column integerGrams directData pair1257 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair2231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair2231 22 36 57 65 0 0 0 0 0 pair_query1257.permutations pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair2231 1257 2231 34 1 16 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 57 65 36 82 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query4391 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 65 57 36 112 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1539 ordered_query3855 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 57 65 22 112 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2469 ordered_query4377
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 65 57 22 82 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2477 ordered_query3841 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_2274 :
    rowColumnCheck integerGrams directData pair1257 2274 = true :=
  row_decoded_column integerGrams directData pair1257 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair2274 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1257 pair2274 22 36 64 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1257.permutations
    pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData pair1257 pair2274 1257 2274 34 1 16 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1257 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 66 36 80 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1538 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 66 64 36 114 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1540 ordered_query4324
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 64 66 22 114 3 6 13 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2476 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 66 64 22 80 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2478
    ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1258_0770 :
    rowColumnCheck integerGrams directData pair1258 770 = true :=
  row_decoded_column integerGrams directData pair1258 pair0770 770 pair_query0770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair0770 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258
    pair0770 22 37 12 44 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1258.permutations pair_query0770.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1258 pair0770 1258 770 67 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1258 pair_query0770 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 44 37 2 1 16 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1486 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44
    12 37 65 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1518 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 44 22 65 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2491
    ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 44 12 22 2 1 7 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2523 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0286 (by decide +kernel) )) scalar036_02)

theorem coefficient_1258_0979 :
    rowColumnCheck integerGrams directData pair1258 979 = true :=
  row_decoded_column integerGrams directData pair1258 pair0979 979 pair_query0979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair0979 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258
    pair0979 22 37 16 43 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1258.permutations pair_query0979.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1258 pair0979 1258 979 67 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1258 pair_query0979 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 43 37 64 1 14 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1490 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0577 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 16 37 3 2 7 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 16 43 22 3 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2495
    ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 16 22 64 1 7 4 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0284
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1258_1172 :
    rowColumnCheck integerGrams directData pair1258 1172 = true :=
  row_decoded_column integerGrams directData pair1258 pair1172 1172 pair_query1172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair1172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258 pair1172 22 37 20 42 0 0 0 0 0 pair_query1258.permutations pair_query1172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1258 pair1172 1258 1172 67 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1258 pair_query1172 holo_map067 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    20 42 37 68 1 34 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1377 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 42 20 37 7 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1516 ordered_query1377 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 20 42 22 7 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2499 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 20 22 68 1 7 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1362 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0304 (by decide +kernel) )) scalar065_10)

theorem coefficient_1258_1217 :
    rowColumnCheck integerGrams directData pair1258 1217 = true :=
  row_decoded_column integerGrams directData pair1258 pair1217 1217 pair_query1217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair1217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258 pair1217 22 37 21 41 0 0 0 0 0 pair_query1258.permutations pair_query1217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1258 pair1217 1258 1217 67 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1258 pair_query1217 holo_map067 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    21 41 37 4 1 34 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1377 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 41 21 37 71 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1515 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 41 22 71 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2500 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 21 22 4 1 7 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query1429 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0304 (by decide +kernel) )) scalar065_10)

theorem coefficient_1258_1258 :
    rowColumnCheck integerGrams directData pair1258 1258 = true :=
  row_decoded_column integerGrams directData pair1258 pair1258 1258 pair_query1258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair1258 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1258 pair1258 22 37 22 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1258.permutations
    pair_query1258.permutations (row_hnum_of_cached_queries integerGrams directData pair1258 pair1258 1258 1258 67 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1258
    pair_query1258 holo_map067 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 37 37 0 0 22 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1496 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1511 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 37 22 37 67 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1511 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 37 22 67 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2501 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 22 22 0 0 37 22 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2501 (by decide +kernel) )) scalar036_03)

theorem coefficient_1258_1554 :
    rowColumnCheck integerGrams directData pair1258 1554 = true :=
  row_decoded_column integerGrams directData pair1258 pair1554 1554 pair_query1554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair1554 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258 pair1554 22 37 29 46 0 0 0 0 0 pair_query1258.permutations pair_query1554.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1258 pair1554 1258 1554 67 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1258 pair_query1554 holo_map067 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29
    46 37 32 1 36 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1457 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 46 29 37 99 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1520 ordered_query1980 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 29 46 22 99 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2508 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 29 22 32 1 7 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1258_1791 :
    rowColumnCheck integerGrams directData pair1258 1791 = true :=
  row_decoded_column integerGrams directData pair1258 pair1791 1791 pair_query1791.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair1791 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258 pair1791 22 37 36 45 0 0 0 0 0 pair_query1258.permutations pair_query1791.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1258 pair1791 1258 1791 67 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1258 pair_query1791 holo_map067 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36
    45 37 34 1 26 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1057 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 45 36 37 97 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1519 ordered_query2449 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 36 45 22 97 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2515 ordered_query3037
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 36 22 34 1 7 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2524 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_1258_2184 :
    rowColumnCheck integerGrams directData pair1258 2184 = true :=
  row_decoded_column integerGrams directData pair1258 pair2184 2184 pair_query2184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair2184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258 pair2184 22 37 53 64 0 0 0 0 0 pair_query1258.permutations pair_query2184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1258 pair2184 1258 2184 67 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1258 pair_query2184 holo_map067 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 53
    64 37 19 2 7 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1527 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 64 53 37 80 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1538 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 64 22 80 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2532 ordered_query4310
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 64 53 22 19 2 20 16 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2543 ordered_query3573 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1258_2196 :
    rowColumnCheck integerGrams directData pair1258 2196 = true :=
  row_decoded_column integerGrams directData pair1258 pair2196 2196 pair_query2196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1258 pair2196 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1258 pair2196 22 37 54 63 0 0 0 0 0 pair_query1258.permutations pair_query2196.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1258 pair2196 1258 2196 67 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1258 pair_query2196 holo_map067 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54
    63 37 81 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1528 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 63 54 37 18 2 7 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1537 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 54 63 22 18 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2533 ordered_query4243
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 54 22 81 2 20 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2542 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1259_0824 :
    rowColumnCheck integerGrams directData pair1259 824 = true :=
  row_decoded_column integerGrams directData pair1259 pair0824 824 pair_query0824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1259 pair0824 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1259
    pair0824 22 38 13 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1259.permutations pair_query0824.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1259 pair0824 1259 824 75 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1259 pair_query0824 holo_map075
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 44 38 10 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1487 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 13 38 65 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1518 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 13 44 22 65 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2559 ordered_query2970 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 13 22 10 2 5 4 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2590 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144 (by decide +kernel) )) scalar036_00)

theorem coefficient_1259_1029 :
    rowColumnCheck integerGrams directData pair1259 1029 = true :=
  row_decoded_column integerGrams directData pair1259 pair1029 1029 pair_query1029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1259 pair1029 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1259
    pair1029 22 38 17 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1259.permutations pair_query1029.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1259 pair1029 1259 1029 75 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1259 pair_query1029 holo_map075
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 43 38 72 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1491 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 17 38 3 2 7 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1177 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 17 43 22 3 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2563
    ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 17 22 72 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2589 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1259_1259 :
    rowColumnCheck integerGrams directData pair1259 1259 = true :=
  row_decoded_column integerGrams directData pair1259 pair1259 1259 pair_query1259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1259 pair1259 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1259
    pair1259 22 38 22 38 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1259.permutations pair_query1259.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1259 pair1259 1259 1259 75 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1259 pair_query1259 holo_map075
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 38 38 0 0 22 38 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 38
    22 38 75 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1512 ordered_query1512 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 22 38 22 75 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2568
    ordered_query2568 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 22 22 0 0 38 22 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2584 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2568 (by decide +kernel) )) scalar036_04)

theorem coefficient_1260_0877 :
    rowColumnCheck integerGrams directData pair1260 877 = true :=
  row_decoded_column integerGrams directData pair1260 pair0877 877 pair_query0877.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1260 pair0877 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1260
    pair0877 22 39 14 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1260.permutations pair_query0877.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1260 pair0877 1260 877 203 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1260 pair_query0877 holo_map203
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 44 39 138 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1488 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 14 39 65 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1518 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 14 44 22 65 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2627 ordered_query2970 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 14 22 138 2 5 4 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2657 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144 (by decide +kernel) )) scalar036_00)

theorem coefficient_1260_1078 :
    rowColumnCheck integerGrams directData pair1260 1078 = true :=
  row_decoded_column integerGrams directData pair1260 pair1078 1078 pair_query1078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1260 pair1078 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1260
    pair1078 22 39 18 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1260.permutations pair_query1078.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1260 pair1078 1260 1078 203 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1260 pair_query1078 holo_map203
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 43 39 200 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1492 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 18 39 3 2 7 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1245 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 18 43 22 3 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2631
    ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 18 22 200 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2656 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1260_1260 :
    rowColumnCheck integerGrams directData pair1260 1260 = true :=
  row_decoded_column integerGrams directData pair1260 pair1260 1260 pair_query1260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1260 pair1260 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1260
    pair1260 22 39 22 39 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1260.permutations pair_query1260.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1260 pair1260 1260 1260 203 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1260 pair_query1260 holo_map203
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 39 39 0 0 22 39 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1513 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 39
    22 39 203 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1513 ordered_query1513 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 22 39 22 203 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2635
    ordered_query2635 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 22 22 0 0 39 22 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2652 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2635 (by decide +kernel) )) scalar036_04)

theorem coefficient_1261_0929 :
    rowColumnCheck integerGrams directData pair1261 929 = true :=
  row_decoded_column integerGrams directData pair1261 pair0929 929 pair_query0929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1261 pair0929 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1261
    pair0929 22 40 15 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1261.permutations pair_query0929.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1261 pair0929 1261 929 195 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1261 pair_query0929 holo_map195
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 44 40 130 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1489 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 15 40 65 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1518 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 44 22 65 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2695 ordered_query2970 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 15 22 130 2 5 4 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2724 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144 (by decide +kernel) )) scalar036_00)

theorem coefficient_1261_1126 :
    rowColumnCheck integerGrams directData pair1261 1126 = true :=
  row_decoded_column integerGrams directData pair1261 pair1126 1126 pair_query1126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1261 pair1126 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1261
    pair1126 22 40 19 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1261.permutations pair_query1126.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1261 pair1126 1261 1126 195 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1261 pair_query1126 holo_map195
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 43 40 192 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1493 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 19 40 3 2 7 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1313 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 19 43 22 3 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2699
    ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 19 22 192 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2723 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1261_1261 :
    rowColumnCheck integerGrams directData pair1261 1261 = true :=
  row_decoded_column integerGrams directData pair1261 pair1261 1261 pair_query1261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1261 pair1261 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1261
    pair1261 22 40 22 40 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1261.permutations pair_query1261.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1261 pair1261 1261 1261 195 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1261 pair_query1261 holo_map195
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 40 40 0 0 22 40 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 40
    22 40 195 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1514 ordered_query1514 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 22 40 22 195 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2702
    ordered_query2702 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 22 22 0 0 40 22 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2720 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2702 (by decide +kernel) )) scalar036_04)

theorem coefficient_1262_0544 :
    rowColumnCheck integerGrams directData pair1262 544 = true :=
  row_decoded_column integerGrams directData pair1262 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair0544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262 pair0544 22 41 8 44 0 0 0 0 0 pair_query1262.permutations pair_query0544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1262 pair0544 1262 544 71 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1262 pair_query0544 holo_map071 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8
    44 41 6 2 19 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 44 8 41 65 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1518 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 44 22 65 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2755 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 8 22 6 2 5 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2791 ordered_query0558 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_1262_0978 :
    rowColumnCheck integerGrams directData pair1262 978 = true :=
  row_decoded_column integerGrams directData pair1262 pair0978 978 pair_query0978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair0978 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262 pair0978 22 41 16 42 0 0 0 0 0 pair_query1262.permutations pair_query0978.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1262 pair0978 1262 978 71 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1262 pair_query0978 holo_map071 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    16 42 41 64 1 14 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 42 16 41 7 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1516 ordered_query1113 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 16 42 22 7 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2763 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 16 22 64 1 37 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query1094 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1484 (by decide +kernel) )) scalar065_10)

theorem coefficient_1262_1173 :
    rowColumnCheck integerGrams directData pair1262 1173 = true :=
  row_decoded_column integerGrams directData pair1262 pair1173 1173 pair_query1173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair1173 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262
    pair1173 22 41 20 43 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1262.permutations pair_query1173.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1262 pair1173 1262 1173 71 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1262 pair_query1173
    holo_map071 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 43 41 68 1 34 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1494 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1397 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    43 20 41 3 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1381 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 20 43 22 3 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2767 ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 43 20 22 68 1 27 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2790 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1104 (by decide +kernel) )) scalar036_01)

theorem coefficient_1262_1213 :
    rowColumnCheck integerGrams directData pair1262 1213 = true :=
  row_decoded_column integerGrams directData pair1262 pair1213 1213 pair_query1213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair1213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262 pair1213 22 41 21 37 0 0 0 0 0 pair_query1262.permutations pair_query1213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1262 pair1213 1262 1213 71 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1262 pair_query1213 holo_map071 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    21 37 41 4 1 34 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1367 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 37 21 41 67 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query1448 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 21 37 22 67 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2768 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 21 22 4 1 17 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query1429 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1262_1262 :
    rowColumnCheck integerGrams directData pair1262 1262 = true :=
  row_decoded_column integerGrams directData pair1262 pair1262 1262 pair_query1262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair1262 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262
    pair1262 22 41 22 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1262.permutations pair_query1262.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1262 pair1262 1262 1262 71 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1262 pair_query1262 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 41 41 0 0 22 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 41
    22 41 71 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1515 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 41 22 71 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2769
    ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 22 22 0 0 41 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2769 (by decide +kernel) )) scalar056_13)

theorem coefficient_1262_1516 :
    rowColumnCheck integerGrams directData pair1262 1516 = true :=
  row_decoded_column integerGrams directData pair1262 pair1516 1516 pair_query1516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair1516 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262
    pair1516 22 41 28 46 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1262.permutations pair_query1516.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1262 pair1516 1262 1516 71 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1262 pair_query1516 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 46 41 36 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1502 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 46
    28 41 99 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1520 ordered_query1917 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 28 46 22 99 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2775
    ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 28 22 36 2 5 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2793 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0162 (by decide +kernel) )) scalar056_06)

theorem coefficient_1262_1760 :
    rowColumnCheck integerGrams directData pair1262 1760 = true :=
  row_decoded_column integerGrams directData pair1262 pair1760 1760 pair_query1760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair1760 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1262 pair1760 22 41 35 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1262.permutations
    pair_query1760.permutations (row_hnum_of_cached_queries integerGrams directData pair1262 pair1760 1262 1760 71 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1262
    pair_query1760 holo_map071 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35 45 41 38 2 23 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1509 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    45 35 41 97 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1519 ordered_query2386 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 35 45 22 97 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2782 ordered_query3037 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 45 35 22 38 2 5 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2792 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) )) scalar056_02)

theorem coefficient_1262_2170 :
    rowColumnCheck integerGrams directData pair1262 2170 = true :=
  row_decoded_column integerGrams directData pair1262 pair2170 2170 pair_query2170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair2170 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1262 pair2170 22 41 52 64 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1262.permutations
    pair_query2170.permutations (row_hnum_of_cached_queries integerGrams directData pair1262 pair2170 1262 2170 71 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1262
    pair_query2170 holo_map071 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 52 64 41 23 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1526 ordered_query4329 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    64 52 41 80 2 5 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1538 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 64 22 80 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2799 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 64 52 22 23 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2811 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_1262_2195 :
    rowColumnCheck integerGrams directData pair1262 2195 = true :=
  row_decoded_column integerGrams directData pair1262 pair2195 2195 pair_query2195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1262 pair2195 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1262
    pair2195 22 41 54 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1262.permutations pair_query2195.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1262 pair2195 1262 2195 71 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1262 pair_query2195 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 62 41 81 2 5 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1528 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 62 54 41 22 3 4 15 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1536 ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 54 62 22 22 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2801
    ordered_query4176 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62 54 22 81 2 23 14
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2809 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1263_0302 :
    rowColumnCheck integerGrams directData pair1263 302 = true :=
  row_decoded_column integerGrams directData pair1263 pair0302 302 pair_query0302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair0302 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263 pair0302 22 42 4 44 0 0 0 0 0 pair_query1263.permutations pair_query0302.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1263 pair0302 1263 302 7 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1263 pair_query0302 holo_map007 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 44
    42 70 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 44 4 42 65 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1518 ordered_query0310 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 4 44 22 65 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2818 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 4 22 70 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2858 ordered_query0290 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_1263_0977 :
    rowColumnCheck integerGrams directData pair1263 977 = true :=
  row_decoded_column integerGrams directData pair1263 pair0977 977 pair_query0977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair0977 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263 pair0977 22 42 16 41 0 0 0 0 0 pair_query1263.permutations pair_query0977.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1263 pair0977 1263 977 7 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1263 pair_query0977 holo_map007 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 41
    42 64 1 14 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0597 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 41 16 42 71 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1515 ordered_query1114 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 16 41 22 71 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2830 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 16 22 64 1 27 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query1094 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1084 (by decide +kernel) )) scalar065_10)

theorem coefficient_1263_1167 :
    rowColumnCheck integerGrams directData pair1263 1167 = true :=
  row_decoded_column integerGrams directData pair1263 pair1167 1167 pair_query1167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair1167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263 pair1167 22 42 20 37 0 0 0 0 0 pair_query1263.permutations pair_query1167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1263 pair1167 1263 1167 7 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1263 pair_query1167 holo_map007 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20
    37 42 68 1 34 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1367 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 37 20 42 67 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query1382 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 20 37 22 67 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2834 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 20 22 68 1 17 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query1362
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1263_1219 :
    rowColumnCheck integerGrams directData pair1263 1219 = true :=
  row_decoded_column integerGrams directData pair1263 pair1219 1219 pair_query1219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair1219 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263
    pair1219 22 42 21 43 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1263.permutations pair_query1219.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1263 pair1219 1263 1219 7 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1263 pair_query1219 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 43 42 4 1 34 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1495 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1397 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 21 42 3 2 7 6 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1449 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 21 43 22 3 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2835
    ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 21 22 4 1 27 24 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2857 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1104
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1263_1263 :
    rowColumnCheck integerGrams directData pair1263 1263 = true :=
  row_decoded_column integerGrams directData pair1263 pair1263 1263 pair_query1263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair1263 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263
    pair1263 22 42 22 42 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1263.permutations pair_query1263.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1263 pair1263 1263 1263 7 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1263 pair_query1263 holo_map007 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 42 42 0 0 22 42 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1496
    ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 42 22 42 7 3 4 4 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1516 ordered_query1516 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 22 42 22 7 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2836 ordered_query2836 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 22 22 0 0 42 22 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2856 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2836 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_1263_1477 :
    rowColumnCheck integerGrams directData pair1263 1477 = true :=
  row_decoded_column integerGrams directData pair1263 pair1477 1477 pair_query1477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair1477 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1263 pair1477 22 42 27 46 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1263.permutations
    pair_query1477.permutations (row_hnum_of_cached_queries integerGrams directData pair1263 pair1477 1263 1477 7 3 4 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1263
    pair_query1477 holo_map007 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 46 42 100 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1501 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 46 27 42 99 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1520 ordered_query1851 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 27 46 22 99 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2841 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    46 27 22 100 2 5 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2860 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) )) scalar056_02)

theorem coefficient_1263_1728 :
    rowColumnCheck integerGrams directData pair1263 1728 = true :=
  row_decoded_column integerGrams directData pair1263 pair1728 1728 pair_query1728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair1728 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263
    pair1728 22 42 34 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1263.permutations pair_query1728.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1263 pair1728 1263 1728 7 3 4 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1263 pair_query1728 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 45 42 102 2 23 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1508 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 45 34 42 97 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1519 ordered_query2320 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 34 45 22 97 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2848
    ordered_query3037 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 34 22 102 2 5 26
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2859 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1263_2155 :
    rowColumnCheck integerGrams directData pair1263 2155 = true :=
  row_decoded_column integerGrams directData pair1263 pair2155 2155 pair_query2155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair2155 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1263
    pair2155 22 42 51 64 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1263.permutations pair_query2155.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1263 pair2155 1263 2155 7 3 4 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1263 pair_query2155 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 51 64 42 87 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1525 ordered_query4330 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 51 42 80 2 5 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1538 ordered_query3459 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 51 64 22 80 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2865
    ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 64 51 22 87 3 14 9 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2878 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1263_2194 :
    rowColumnCheck integerGrams directData pair1263 2194 = true :=
  row_decoded_column integerGrams directData pair1263 pair2194 2194 pair_query2194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1263 pair2194 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1263 pair2194 22 42 54 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1263.permutations
    pair_query2194.permutations (row_hnum_of_cached_queries integerGrams directData pair1263 pair2194 1263 2194 7 3 4 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1263
    pair_query2194 holo_map007 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 61 42 81 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1528 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    61 54 42 86 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1535 ordered_query3660 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 54 61 22 86 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2868 ordered_query4109 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 61 54 22 81 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2875 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) )) scalar056_02)

theorem coefficient_1264_0044 :
    rowColumnCheck integerGrams directData pair1264 44 = true :=
  row_decoded_column integerGrams directData pair1264 pair0044 44 pair_query0044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair0044 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1264 pair0044 22 43 0 44 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1264.permutations
    pair_query0044.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair0044 1264 44 3 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query0044 holo_map003 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 44 43 66 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1474 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    44 0 43 65 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1518 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 44 22 65 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2881
    ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 0 22 66 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2925 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_1264_0973 :
    rowColumnCheck integerGrams directData pair1264 973 = true :=
  row_decoded_column integerGrams directData pair1264 pair0973 973 pair_query0973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair0973 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1264 pair0973 22 43 16 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1264.permutations
    pair_query0973.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair0973 1264 973 3 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query0973 holo_map003 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 37 43 64 1 14 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1490 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    37 16 43 67 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1511 ordered_query1115 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 16 37 22 67 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2897
    ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 16 22 64 1 17 4 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2918 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0684
    (by decide +kernel) )) scalar063_03)

theorem coefficient_1264_1024 :
    rowColumnCheck integerGrams directData pair1264 1024 = true :=
  row_decoded_column integerGrams directData pair1264 pair1024 1024 pair_query1024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1024 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1264 pair1024 22 43 17 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1264.permutations
    pair_query1024.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair1024 1264 1024 3 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query1024 holo_map003 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 38 43 72 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1491 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    38 17 43 75 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1512 ordered_query1182 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 17 38 22 75 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2898
    ordered_query2568 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 17 22 72 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2919 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1264_1074 :
    rowColumnCheck integerGrams directData pair1264 1074 = true :=
  row_decoded_column integerGrams directData pair1264 pair1074 1074 pair_query1074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1074 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1264 pair1074 22 43 18 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1264.permutations
    pair_query1074.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair1074 1264 1074 3 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query1074 holo_map003 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 39 43 200 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1492 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    39 18 43 203 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1513 ordered_query1249 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 18 39 22 203 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2899
    ordered_query2635 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 18 22 200 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2920 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1264_1123 :
    rowColumnCheck integerGrams directData pair1264 1123 = true :=
  row_decoded_column integerGrams directData pair1264 pair1123 1123 pair_query1123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1123 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1264 pair1123 22 43 19 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1264.permutations
    pair_query1123.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair1123 1264 1123 3 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query1123 holo_map003 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 40 43 192 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1493 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    40 19 43 195 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1514 ordered_query1316 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 19 40 22 195 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2900
    ordered_query2702 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 19 22 192 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2921 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1264_1171 :
    rowColumnCheck integerGrams directData pair1264 1171 = true :=
  row_decoded_column integerGrams directData pair1264 pair1171 1171 pair_query1171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1171 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1264 pair1171 22 43 20 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1264.permutations
    pair_query1171.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair1171 1264 1171 3 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query1171 holo_map003 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 41 43 68 1 34 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1494 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1387 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 41 20 43 71 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1515 ordered_query1383 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 41 22 71 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2901 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 41 20 22 68 1 37 24 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2922 ordered_query1362 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1504 (by decide +kernel) )) scalar063_00)

theorem coefficient_1264_1218 :
    rowColumnCheck integerGrams directData pair1264 1218 = true :=
  row_decoded_column integerGrams directData pair1264 pair1218 1218 pair_query1218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1218 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1264 pair1218 22 43 21 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1264.permutations
    pair_query1218.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair1218 1264 1218 3 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query1218 holo_map003 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 42 43 4 1 34 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1495 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    42 21 43 7 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1516 ordered_query1450 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 21 42 22 7 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2902
    ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 21 22 4 1 37 24 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2923 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1504
    (by decide +kernel) )) scalar063_00)

theorem coefficient_1264_1264 :
    rowColumnCheck integerGrams directData pair1264 1264 = true :=
  row_decoded_column integerGrams directData pair1264 pair1264 1264 pair_query1264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1264 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1264
    pair1264 22 43 22 43 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1264.permutations pair_query1264.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1264 pair1264 1264 1264 3 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1264 pair_query1264 holo_map003
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 43 43 0 0 22 43 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43
    22 43 3 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1517 ordered_query1517 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 22 43 22 3 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2903 ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 43 22 22 0 0 43 22 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2924 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2903 (by decide +kernel) )) scalar063_06)

theorem coefficient_1264_1311 :
    rowColumnCheck integerGrams directData pair1264 1311 = true :=
  row_decoded_column integerGrams directData pair1264 pair1311 1311 pair_query1311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1264 pair1311 22 43 23 46 0 0 0 0 0 pair_query1264.permutations pair_query1311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1264 pair1311 1264 1311 3 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1264 pair_query1311 holo_map003 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23
    46 43 96 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 46 23 43 99 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1520 ordered_query1584 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 23 46 22 99 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2904 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46 23 22 96 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2927 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_1264_1590 :
    rowColumnCheck integerGrams directData pair1264 1590 = true :=
  row_decoded_column integerGrams directData pair1264 pair1590 1590 pair_query1590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair1590 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1264 pair1590 22 43 30 45 0 0 0 0 0 pair_query1264.permutations pair_query1590.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1264 pair1590 1264 1590 3 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1264 pair_query1590 holo_map003 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30
    45 43 98 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 45 30 43 97 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1519 ordered_query2053 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 30 45 22 97 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2911 ordered_query3037
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 30 22 98 2 5 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2926 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1264_2085 :
    rowColumnCheck integerGrams directData pair1264 2085 = true :=
  row_decoded_column integerGrams directData pair1264 pair2085 2085 pair_query2085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair2085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1264 pair2085 22 43 47 64 0 0 0 0 0 pair_query1264.permutations pair_query2085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1264 pair2085 1264 2085 3 2 7 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1264 pair_query2085 holo_map003 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 47
    64 43 83 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1521 ordered_query4331 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 64 47 43 80 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1538 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 64 22 80 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2928 ordered_query4310
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 64 47 22 83 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2945 ordered_query3171 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1264_2190 :
    rowColumnCheck integerGrams directData pair1264 2190 = true :=
  row_decoded_column integerGrams directData pair1264 pair2190 2190 pair_query2190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair2190 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1264 pair2190 22 43 54 57 0 0 0 0 0 pair_query1264.permutations pair_query2190.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1264 pair2190 1264 2190 3 2 7 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1264 pair_query2190 holo_map003 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54
    57 43 81 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1528 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 57 54 43 82 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query3661 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 54 57 22 82 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2935 ordered_query3841
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 54 22 81 2 21 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2938 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )) scalar065_10)

theorem coefficient_1264_2211 :
    rowColumnCheck integerGrams directData pair1264 2211 = true :=
  row_decoded_column integerGrams directData pair1264 pair2211 2211 pair_query2211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair2211 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1264 pair2211 22 43 55 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1264.permutations
    pair_query2211.permutations (row_hnum_of_cached_queries integerGrams directData pair1264 pair2211 1264 2211 3 2 7 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1264
    pair_query2211 holo_map003 holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 55 66 43 113 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1529 ordered_query4465 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 66 55 43 114 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1540 ordered_query3728
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 55 66 22 114 3 16 13 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2936 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 66 55 22 113 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2947 ordered_query3707 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_1264_2221 :
    rowColumnCheck integerGrams directData pair1264 2221 = true :=
  row_decoded_column integerGrams directData pair1264 pair2221 2221 pair_query2221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1264 pair2221 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1264
    pair2221 22 43 56 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1264.permutations pair_query2221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1264 pair2221 1264 2221 3 2 7 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1264 pair_query2221 holo_map003 holo_dim2
    holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 56 65 43 115 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1530 ordered_query4398 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 65 56 43 112 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1539 ordered_query3795 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 56 65 22 112 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2937
    ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 65 56 22 115 3 14 13
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2946 ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1265_0043 :
    rowColumnCheck integerGrams directData pair1265 43 = true :=
  row_decoded_column integerGrams directData pair1265 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1265 pair0043 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1265 pair0043 22 44 0 43 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1265.permutations
    pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData pair1265 pair0043 1265 43 65 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1265
    pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 43 44 66 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1474 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    43 0 44 3 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1517 ordered_query0044 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 0 43 22 3 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2948 ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 43 0 22 66 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2991 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_1265_0300 :
    rowColumnCheck integerGrams directData pair1265 300 = true :=
  row_decoded_column integerGrams directData pair1265 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1265 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1265 pair0300 22 44 4 42 0 0 0 0 0 pair_query1265.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1265 pair0300 1265 300 65 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1265 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    4 42 44 70 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 42 4 44 7 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1516 ordered_query0312 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 4 42 22 7 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2952 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 4 22 70 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2990 ordered_query0290 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_1265_0541 :
    rowColumnCheck integerGrams directData pair1265 541 = true :=
  row_decoded_column integerGrams directData pair1265 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1265 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1265 pair0541 22 44 8 41 0 0 0 0 0 pair_query1265.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1265 pair0541 1265 541 65 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1265 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    8 41 44 6 2 19 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 41 8 44 71 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1515 ordered_query0580 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 8 41 22 71 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2956 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 8 22 6 2 14 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2989 ordered_query0558 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
