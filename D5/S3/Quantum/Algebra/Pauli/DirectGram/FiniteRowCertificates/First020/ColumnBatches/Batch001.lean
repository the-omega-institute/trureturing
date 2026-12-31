/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch001.coefficient_1152_0206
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1152_0206 :
    rowColumnCheck integerGrams directData pair1152 206 = true :=
  row_decoded_column integerGrams directData pair1152 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair0206 20 22 3 11 0 0 0 0 0 pair_query1152.permutations pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair0206 1152 206 68 1 14 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    3 11 22 134 3 11 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 11 3 22 194 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1351 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 3 11 20 194 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 3 20 134 3 13 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1485 ordered_query0221 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_1152_0270 :
    rowColumnCheck integerGrams directData pair1152 270 = true :=
  row_decoded_column integerGrams directData pair1152 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0270 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair0270 20 22 4 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1152.permutations
    pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair0270 1152 270 68 1 14 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 12 22 2 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1344 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 12 4 22 70 2 18 8 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1352 ordered_query0290 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 12 20 70 2 19 9 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1478 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0541 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 12 4 20 2 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1486 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1152_0333 :
    rowColumnCheck integerGrams directData pair1152 333 = true :=
  row_decoded_column integerGrams directData pair1152 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0333 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair0333 20 22 5 13 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1152.permutations
    pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair0333 1152 333 68 1 14 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 13 22 10 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1345 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 13 5 22 78 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1353 ordered_query0357 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 13 20 78 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1479 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 13 5 20 10 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1487 ordered_query0355 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1152_0395 :
    rowColumnCheck integerGrams directData pair1152 395 = true :=
  row_decoded_column integerGrams directData pair1152 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0395 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair0395 20 22 6 14 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1152.permutations
    pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair0395 1152 395 68 1 14 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 14 22 138 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1346 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 14 6 22 206 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1354 ordered_query0424 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 14 20 206 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1480 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 14 6 20 138 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1488 ordered_query0422 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1152_0456 :
    rowColumnCheck integerGrams directData pair1152 456 = true :=
  row_decoded_column integerGrams directData pair1152 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0456 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair0456 20 22 7 15 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1152.permutations
    pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair0456 1152 456 68 1 14 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 15 22 130 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1347 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 15 7 22 198 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1355 ordered_query0491 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 15 20 198 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1481 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 15 7 20 130 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1489 ordered_query0489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1152_0957 :
    rowColumnCheck integerGrams directData pair1152 957 = true :=
  row_decoded_column integerGrams directData pair1152 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair0957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair0957 20 22 16 21 0 0 0 0 0 pair_query1152.permutations pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair0957 1152 957 68 1 14 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    16 21 22 4 1 14 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 21 16 22 64 1 34 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 21 20 64 1 14 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 16 20 4 1 34 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query1092 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) )) scalar065_10)

theorem coefficient_1152_1152 :
    rowColumnCheck integerGrams directData pair1152 1152 = true :=
  row_decoded_column integerGrams directData pair1152 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1152 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152
    pair1152 20 22 20 22 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1152.permutations pair_query1152.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1152 pair1152 1152 1152 68 1 14 14 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1152 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 22 22 0 0 20 22 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22
    20 22 68 1 24 24 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1362 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 22 20 68 1 34 34 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1494
    ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1394 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 20 20 0 0 22 20 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1496 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1494 (by decide +kernel) )) scalar065_14)

theorem coefficient_1152_1293 :
    rowColumnCheck integerGrams directData pair1152 1293 = true :=
  row_decoded_column integerGrams directData pair1152 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair1293 20 22 23 28 0 0 0 0 0 pair_query1152.permutations pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair1293 1152 1293 68 1 14 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 23 28 22 36 2 25 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 23 22 96 2 27 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query1563 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23 28 20 96 2 25 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query1497 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28
    23 20 36 2 27 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1502 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1152_1460 :
    rowColumnCheck integerGrams directData pair1152 1460 = true :=
  row_decoded_column integerGrams directData pair1152 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1460 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair1460 20 22 27 29 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1152.permutations
    pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair1460 1152 1460 68 1 14 15 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1152
    pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 29 22 32 1 34 26 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1367 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1386 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 29 27 22 100 2 26 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1369 ordered_query1831 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 29 20 100 2 27 23 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1501 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 27 20 32 1 36 24 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1503 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1464 (by decide +kernel) )) scalar065_13)

theorem coefficient_1152_1580 :
    rowColumnCheck integerGrams directData pair1152 1580 = true :=
  row_decoded_column integerGrams directData pair1152 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair1580 20 22 30 35 0 0 0 0 0 pair_query1152.permutations pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair1580 1152 1580 68 1 14 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 30 35 22 38 2 21 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 35 30 22 98 2 23 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1375 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30 35 20 98 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35 30 20 38 2 23 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1509 ordered_query2030
    mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_1152_1719 :
    rowColumnCheck integerGrams directData pair1152 1719 = true :=
  row_decoded_column integerGrams directData pair1152 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1719 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair1719 20 22 34 36 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1152.permutations
    pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair1719 1152 1719 68 1 14 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1152
    pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 36 22 34 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1374 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 36 34 22 102 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1376 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 36 20 102 2 23 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1508 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    36 34 20 34 1 26 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1510 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_1152_1818 :
    rowColumnCheck integerGrams directData pair1152 1818 = true :=
  row_decoded_column integerGrams directData pair1152 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair1818 20 22 37 42 0 0 0 0 0 pair_query1152.permutations pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair1818 1152 1818 68 1 14 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 37 42 22 7 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1377 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 42 37 22 67 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1382 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 37 42 20 67 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 42 37 20 7 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1516 ordered_query2499 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_1152_1929 :
    rowColumnCheck integerGrams directData pair1152 1929 = true :=
  row_decoded_column integerGrams directData pair1152 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair1929 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair1929 20 22 41 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1152.permutations
    pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair1929 1152 1929 68 1 14 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 41 43 22 3 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1381 ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 43 41 22 71 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1383 ordered_query2769 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 41 43 20 71 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1515 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 43 41 20 3 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1517 ordered_query2767
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1152_2073 :
    rowColumnCheck integerGrams directData pair1152 2073 = true :=
  row_decoded_column integerGrams directData pair1152 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair2073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair2073 20 22 47 52 0 0 0 0 0 pair_query1152.permutations pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair2073 1152 2073 68 1 14 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 47 52 22 23 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 52 47 22 83 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1392 ordered_query3171 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 47 52 20 83 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1521 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 52 47 20 23 3 4 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1526 ordered_query3169 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_1152_2144 :
    rowColumnCheck integerGrams directData pair1152 2144 = true :=
  row_decoded_column integerGrams directData pair1152 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair2144 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair2144 20 22 51 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1152.permutations
    pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair2144 1152 2144 68 1 14 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51 53 22 19 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1391 ordered_query3573 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 53 51 22 87 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1393 ordered_query3439 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 51 53 20 87 3 4 10 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1525 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 53 51 20 19 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1527 ordered_query3437
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1152_2228 :
    rowColumnCheck integerGrams directData pair1152 2228 = true :=
  row_decoded_column integerGrams directData pair1152 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair2228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1152 pair2228 20 22 57 62 0 0 0 0 0 pair_query1152.permutations pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1152 pair2228 1152 2228 68 1 14 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1152 pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 57 62 22 22 3 2 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query4176 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 62 57 22 82 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1402 ordered_query3841 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 57 62 20 82 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query4174
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 62 57 20 22 3 4 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1536 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_1152_2259 :
    rowColumnCheck integerGrams directData pair1152 2259 = true :=
  row_decoded_column integerGrams directData pair1152 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1152 pair2259 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1152 pair2259 20 22 61 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1152.permutations
    pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData pair1152 pair2259 1152 2259 68 1 14 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1152 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 61 63 22 18 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1401 ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 63 61 22 86 3 3 9 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1403 ordered_query4109
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 61 63 20 86 3 4 10 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1535 ordered_query4241 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 63 61 20 18 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1537
    ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1153_0034 :
    rowColumnCheck integerGrams directData pair1153 34 = true :=
  row_decoded_column integerGrams directData pair1153 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0034 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair0034 20 23 0 34 0 0 0 0 0 pair_query1153.permutations pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair0034 1153 34 36 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    0 34 23 6 2 17 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1340 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 0 23 34 1 24 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0023 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 34 20 34 1 10 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1541 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 34 0 20 6 2 20 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1575 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_0288 :
    rowColumnCheck integerGrams directData pair1153 288 = true :=
  row_decoded_column integerGrams directData pair1153 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0288 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair0288 20 23 4 30 0 0 0 0 0 pair_query1153.permutations pair_query0288.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair0288 1153 288 36 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query0288 holo_map036 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 30 23 2 1 14 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 4 23 38 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query0291 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 4 30 20 38 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1545 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 4 20 2 1 20 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1571 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_0351 :
    rowColumnCheck integerGrams directData pair1153 351 = true :=
  row_decoded_column integerGrams directData pair1153 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0351 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair0351 20 23 5 31 0 0 0 0 0 pair_query1153.permutations pair_query0351.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair0351 1153 351 36 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query0351 holo_map036 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    5 31 23 10 2 11 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1345 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 31 5 23 46 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1371 ordered_query0358 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 5 31 20 46 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1546 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 31 5 20 10 2 20 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1572 ordered_query0355 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_0413 :
    rowColumnCheck integerGrams directData pair1153 413 = true :=
  row_decoded_column integerGrams directData pair1153 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0413 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair0413 20 23 6 32 0 0 0 0 0 pair_query1153.permutations pair_query0413.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair0413 1153 413 36 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query0413 holo_map036 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    6 32 23 138 2 11 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1346 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 32 6 23 174 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1372 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 32 20 174 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1547 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 32 6 20 138 2 20 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1573 ordered_query0422 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_0474 :
    rowColumnCheck integerGrams directData pair1153 474 = true :=
  row_decoded_column integerGrams directData pair1153 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0474 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair0474 20 23 7 33 0 0 0 0 0 pair_query1153.permutations pair_query0474.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair0474 1153 474 36 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query0474 holo_map036 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    7 33 23 130 2 11 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1347 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 33 7 23 166 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1373 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 33 20 166 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1548 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 33 7 20 130 2 20 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1574 ordered_query0489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_0536 :
    rowColumnCheck integerGrams directData pair1153 536 = true :=
  row_decoded_column integerGrams directData pair1153 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0536 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1153 pair0536 20 23 8 36 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1153.permutations
    pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData pair1153 pair0536 1153 536 36 2 10 8 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1153
    pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 36 23 66 2 19 25 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1348 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    36 8 23 102 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1376 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 8 36 20 102 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1549
    ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 36 8 20 66 2 20 8 28 1 (-1)
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query1577 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) )) scalar056_03)

theorem coefficient_1153_0761 :
    rowColumnCheck integerGrams directData pair1153 761 = true :=
  row_decoded_column integerGrams directData pair1153 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0761 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153
    pair0761 20 23 12 35 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1153.permutations pair_query0761.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1153 pair0761 1153 761 36 2 10 9 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1153 pair_query0761 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 35 23 70 2 18 25 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query1352 ordered_query2368 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 12 23 98 2 23 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1375 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 12 35 20 98 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1553 ordered_query2365 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 35 12 20 70 2 20 9 28 1 (-1) (-34243527198477718498674462165)
    34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query1576 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0569 (by decide +kernel) )) scalar056_08)

theorem coefficient_1153_0963 :
    rowColumnCheck integerGrams directData pair1153 963 = true :=
  row_decoded_column integerGrams directData pair1153 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair0963 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1153 pair0963 20 23 16 27 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1153.permutations
    pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData pair1153 pair0963 1153 963 36 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1153 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 27 23 4 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1356 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 16 23 32 1 34 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1367 ordered_query1095
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 27 20 32 1 20 24 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1557 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0824 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 16 20 4 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query1568
    ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) )) scalar056_09)

theorem coefficient_1153_1153 :
    rowColumnCheck integerGrams directData pair1153 1153 = true :=
  row_decoded_column integerGrams directData pair1153 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair1153 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1153 pair1153 20 23 20 23 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1153.permutations
    pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData pair1153 pair1153 1153 1153 36 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1153 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 23 23 0 0 20 23 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1360 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1363 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 20 23 36 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1363 ordered_query1363
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20 23 20 36 2 20 20 28 (-1) (-1)
    63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query1561 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 20 20 0 0 23 20 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1564
    ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1561 (by decide +kernel) )) scalar056_14)

theorem coefficient_1153_1205 :
    rowColumnCheck integerGrams directData pair1153 1205 = true :=
  row_decoded_column integerGrams directData pair1153 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair1205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair1205 20 23 21 29 0 0 0 0 0 pair_query1153.permutations pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair1205 1153 1205 36 2 10 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 20 21 29 23 64 1 34 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1375 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 29 21 23 100 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1369 ordered_query1430 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21 29 20 100 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1562 ordered_query1963
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 21 20 64 1 5 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1570 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0224 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_1249 :
    rowColumnCheck integerGrams directData pair1153 1249 = true :=
  row_decoded_column integerGrams directData pair1153 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair1249 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair1249 20 23 22 28 0 0 0 0 0 pair_query1153.permutations pair_query1249.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair1249 1153 1249 36 2 10 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query1249 holo_map036 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 20 22 28 23 68 1 24 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 28 22 23 96 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 28 20 96 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1563 ordered_query1896
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 22 20 68 1 5 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1569 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_1932 :
    rowColumnCheck integerGrams directData pair1153 1932 = true :=
  row_decoded_column integerGrams directData pair1153 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair1932 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair1932 20 23 41 46 0 0 0 0 0 pair_query1153.permutations pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair1932 1153 1932 36 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 41 46 23 3 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1381 ordered_query3105 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 46 41 23 39 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1386 ordered_query2770 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 41 46 20 39 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1582 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 46 41 20 3 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1587 ordered_query2767
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_2147 :
    rowColumnCheck integerGrams directData pair1153 2147 = true :=
  row_decoded_column integerGrams directData pair1153 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair2147 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair2147 20 23 51 56 0 0 0 0 0 pair_query1153.permutations pair_query2147.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair2147 1153 2147 36 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query2147 holo_map036 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 51 56 23 19 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1391 ordered_query3775 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 51 23 55 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1396 ordered_query3440 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 51 56 20 55 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1592 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 56 51 20 19 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1597 ordered_query3437
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )) scalar065_10)

theorem coefficient_1153_2262 :
    rowColumnCheck integerGrams directData pair1153 2262 = true :=
  row_decoded_column integerGrams directData pair1153 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1153 pair2262 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1153 pair2262 20 23 61 66 0 0 0 0 0 pair_query1153.permutations pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1153 pair2262 1153 2262 36 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1153 pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 61 66 23 18 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1401 ordered_query4445 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 66 61 23 54 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1406 ordered_query4110 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 61 66 20 54 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1602 ordered_query4442
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 66 61 20 18 2 8 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1607 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )) scalar065_10)

theorem coefficient_1154_0100 :
    rowColumnCheck integerGrams directData pair1154 100 = true :=
  row_decoded_column integerGrams directData pair1154 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154 pair0100 20 24 1 34 0 0 0 0 0 pair_query1154.permutations pair_query0100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1154 pair0100 1154 100 44 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1154 pair_query0100 holo_map044 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 1
    34 24 14 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 1 24 34 1 24 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0091 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 34 20 34 1 11 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1609 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 34 1 20 14 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1642 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1154_0289 :
    rowColumnCheck integerGrams directData pair1154 289 = true :=
  row_decoded_column integerGrams directData pair1154 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0289 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154 pair0289 20 24 4 31 0 0 0 0 0 pair_query1154.permutations pair_query0289.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1154 pair0289 1154 289 44 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1154 pair_query0289 holo_map044 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4
    31 24 2 1 14 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 31 4 24 46 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1371 ordered_query0292 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 4 31 20 46 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1612 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 4 20 2 1 21 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1639 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0844 (by decide +kernel) )) scalar065_10)

theorem coefficient_1154_0350 :
    rowColumnCheck integerGrams directData pair1154 350 = true :=
  row_decoded_column integerGrams directData pair1154 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0350 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154 pair0350 20 24 5 30 0 0 0 0 0 pair_query1154.permutations pair_query0350.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1154 pair0350 1154 350 44 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1154 pair_query0350 holo_map044 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5
    30 24 10 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1345 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 5 24 38 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 5 30 20 38 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1613 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 30 5 20 10 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1638 ordered_query0355 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_1154_0414 :
    rowColumnCheck integerGrams directData pair1154 414 = true :=
  row_decoded_column integerGrams directData pair1154 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0414 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154
    pair0414 20 24 6 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1154.permutations pair_query0414.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1154 pair0414 1154 414 44 3 7 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1154 pair_query0414 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 33 24 138 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1346 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33 6 24 166 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1373 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 33 20 166 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1614 ordered_query2231
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 6 20 138 2 22 2 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1641 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) )) scalar056_06)

theorem coefficient_1154_0473 :
    rowColumnCheck integerGrams directData pair1154 473 = true :=
  row_decoded_column integerGrams directData pair1154 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0473 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1154 pair0473 20 24 7 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1154.permutations
    pair_query0473.permutations (row_hnum_of_cached_queries integerGrams directData pair1154 pair0473 1154 473 44 3 7 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1154
    pair_query0473 holo_map044 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 32 24 130 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1347 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    32 7 24 174 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1372 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 32 20 174 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1615 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    32 7 20 130 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1640 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) )) scalar056_02)

theorem coefficient_1154_0594 :
    rowColumnCheck integerGrams directData pair1154 594 = true :=
  row_decoded_column integerGrams directData pair1154 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0594 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1154 pair0594 20 24 9 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1154.permutations
    pair_query0594.permutations (row_hnum_of_cached_queries integerGrams directData pair1154 pair0594 1154 594 44 3 7 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1154
    pair_query0594 holo_map044 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 36 24 74 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1349 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    36 9 24 102 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1376 ordered_query0627 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 9 36 20 102 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1617
    ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 36 9 20 74 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1644 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1154_0815 :
    rowColumnCheck integerGrams directData pair1154 815 = true :=
  row_decoded_column integerGrams directData pair1154 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair0815 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154
    pair0815 20 24 13 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1154.permutations pair_query0815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1154 pair0815 1154 815 44 3 7 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1154 pair_query0815 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 35 24 78 3 12 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1353 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 13 24 98 2 23 2 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1375 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 35 20 98 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1621 ordered_query2365 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 35 13 20 78 3 14 6 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1643 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) )) scalar056_05)

theorem coefficient_1154_1013 :
    rowColumnCheck integerGrams directData pair1154 1013 = true :=
  row_decoded_column integerGrams directData pair1154 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair1013 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154
    pair1013 20 24 17 27 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1154.permutations pair_query1013.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1154 pair1013 1154 1013 44 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1154 pair_query1013
    holo_map044 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 27 24 12 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1357 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    27 17 24 32 1 34 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1367 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 27 20 32 1 21 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1625 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0864 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 27 17 20 12 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1635 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1154_1154 :
    rowColumnCheck integerGrams directData pair1154 1154 = true :=
  row_decoded_column integerGrams directData pair1154 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1154 pair1154 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1154
    pair1154 20 24 20 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1154.permutations pair_query1154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1154 pair1154 1154 1154 44 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1154 pair_query1154 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 24 24 0 0 20 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24
    20 24 44 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1364 ordered_query1364 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 24 20 44 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1628
    ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 20 20 0 0 24 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1628 (by decide +kernel) )) scalar056_13)

theorem coefficient_1155_0165 :
    rowColumnCheck integerGrams directData pair1155 165 = true :=
  row_decoded_column integerGrams directData pair1155 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155 pair0165 20 25 2 34 0 0 0 0 0 pair_query1155.permutations pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1155 pair0165 1155 165 172 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1155 pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    2 34 25 142 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 2 25 34 1 24 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 34 20 34 1 12 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1677 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 2 20 142 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1709 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1155_0290 :
    rowColumnCheck integerGrams directData pair1155 290 = true :=
  row_decoded_column integerGrams directData pair1155 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155 pair0290 20 25 4 32 0 0 0 0 0 pair_query1155.permutations pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1155 pair0290 1155 290 172 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1155 pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 32 25 2 1 14 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 32 4 25 174 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1372 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 32 20 174 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1679 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 4 20 2 1 22 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1707 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) )) scalar065_10)

theorem coefficient_1155_0353 :
    rowColumnCheck integerGrams directData pair1155 353 = true :=
  row_decoded_column integerGrams directData pair1155 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0353 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1155 pair0353 20 25 5 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1155.permutations
    pair_query0353.permutations (row_hnum_of_cached_queries integerGrams directData pair1155 pair0353 1155 353 172 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1155
    pair_query0353 holo_map172 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 33 25 10 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1345 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    33 5 25 166 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1373 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 33 20 166 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1680 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    33 5 20 10 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1708 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) )) scalar056_02)

theorem coefficient_1155_0411 :
    rowColumnCheck integerGrams directData pair1155 411 = true :=
  row_decoded_column integerGrams directData pair1155 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0411 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155 pair0411 20 25 6 30 0 0 0 0 0 pair_query1155.permutations pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1155 pair0411 1155 411 172 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1155 pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    6 30 25 138 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1346 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 6 25 38 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 30 20 38 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1681 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 6 20 138 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1705 ordered_query0422 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_1155_0472 :
    rowColumnCheck integerGrams directData pair1155 472 = true :=
  row_decoded_column integerGrams directData pair1155 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0472 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155
    pair0472 20 25 7 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1155.permutations pair_query0472.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1155 pair0472 1155 472 172 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1155 pair_query0472
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 31 25 130 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1347 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    31 7 25 46 3 15 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1371 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 31 20 46 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1682
    ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 7 20 130 2 22 2 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1706 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1155_0651 :
    rowColumnCheck integerGrams directData pair1155 651 = true :=
  row_decoded_column integerGrams directData pair1155 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0651 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1155 pair0651 20 25 10 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1155.permutations
    pair_query0651.permutations (row_hnum_of_cached_queries integerGrams directData pair1155 pair0651 1155 651 172 3 7 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1155
    pair_query0651 holo_map172 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 36 25 202 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1350 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    36 10 25 102 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1376 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 10 36 20 102 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1685
    ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 10 20 202 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1711 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1155_0868 :
    rowColumnCheck integerGrams directData pair1155 868 = true :=
  row_decoded_column integerGrams directData pair1155 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair0868 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155
    pair0868 20 25 14 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1155.permutations pair_query0868.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1155 pair0868 1155 868 172 3 7 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1155 pair_query0868 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 35 25 206 3 12 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1354 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 14 25 98 2 23 3 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1375 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 35 20 98 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1689 ordered_query2365 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 14 20 206 3 14 6 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1710 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) )) scalar056_05)

theorem coefficient_1155_1062 :
    rowColumnCheck integerGrams directData pair1155 1062 = true :=
  row_decoded_column integerGrams directData pair1155 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair1062 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155
    pair1062 20 25 18 27 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1155.permutations pair_query1062.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1155 pair1062 1155 1062 172 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1155 pair_query1062
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 27 25 140 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1358 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    27 18 25 32 1 34 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1367 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 27 20 32 1 22 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1693 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 27 18 20 140 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1702 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1155_1155 :
    rowColumnCheck integerGrams directData pair1155 1155 = true :=
  row_decoded_column integerGrams directData pair1155 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1155 pair1155 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1155
    pair1155 20 25 20 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1155.permutations pair_query1155.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1155 pair1155 1155 1155 172 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1155 pair_query1155 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 25 25 0 0 20 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25
    20 25 172 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1365 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 25 20 172 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1695
    ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 20 20 0 0 25 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1695 (by decide +kernel) )) scalar056_13)

theorem coefficient_1156_0229 :
    rowColumnCheck integerGrams directData pair1156 229 = true :=
  row_decoded_column integerGrams directData pair1156 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156 pair0229 20 26 3 34 0 0 0 0 0 pair_query1156.permutations pair_query0229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1156 pair0229 1156 229 164 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1156 pair_query0229 holo_map164 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    3 34 26 134 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 3 26 34 1 24 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 34 20 34 1 13 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1745 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 3 20 134 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1776 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1156_0291 :
    rowColumnCheck integerGrams directData pair1156 291 = true :=
  row_decoded_column integerGrams directData pair1156 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0291 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156 pair0291 20 26 4 33 0 0 0 0 0 pair_query1156.permutations pair_query0291.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1156 pair0291 1156 291 164 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1156 pair_query0291 holo_map164 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 33 26 2 1 14 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 33 4 26 166 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1373 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 33 20 166 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1746 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 4 20 2 1 23 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0924 (by decide +kernel) )) scalar065_10)

theorem coefficient_1156_0352 :
    rowColumnCheck integerGrams directData pair1156 352 = true :=
  row_decoded_column integerGrams directData pair1156 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0352 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156
    pair0352 20 26 5 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1156.permutations pair_query0352.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1156 pair0352 1156 352 164 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1156 pair_query0352
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 32 26 10 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1345 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32 5 26 174 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1372 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 32 20 174 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1747 ordered_query2164
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 5 20 10 2 23 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1774 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) )) scalar056_06)

theorem coefficient_1156_0412 :
    rowColumnCheck integerGrams directData pair1156 412 = true :=
  row_decoded_column integerGrams directData pair1156 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0412 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1156 pair0412 20 26 6 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1156.permutations
    pair_query0412.permutations (row_hnum_of_cached_queries integerGrams directData pair1156 pair0412 1156 412 164 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1156
    pair_query0412 holo_map164 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 31 26 138 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1346 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    31 6 26 46 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1371 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 31 20 46 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1748
    ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 31 6 20 138 2 23 2 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1773 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1156_0471 :
    rowColumnCheck integerGrams directData pair1156 471 = true :=
  row_decoded_column integerGrams directData pair1156 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0471 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156 pair0471 20 26 7 30 0 0 0 0 0 pair_query1156.permutations pair_query0471.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1156 pair0471 1156 471 164 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1156 pair_query0471 holo_map164 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    7 30 26 130 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1347 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 7 26 38 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 30 20 38 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1749 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 7 20 130 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1772 ordered_query0489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_1156_0707 :
    rowColumnCheck integerGrams directData pair1156 707 = true :=
  row_decoded_column integerGrams directData pair1156 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0707 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1156 pair0707 20 26 11 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1156.permutations
    pair_query0707.permutations (row_hnum_of_cached_queries integerGrams directData pair1156 pair0707 1156 707 164 3 7 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1156
    pair_query0707 holo_map164 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 36 26 194 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1351 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    36 11 26 102 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1376 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 11 36 20 102 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1753
    ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 11 20 194 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1778 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1156_0920 :
    rowColumnCheck integerGrams directData pair1156 920 = true :=
  row_decoded_column integerGrams directData pair1156 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair0920 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156
    pair0920 20 26 15 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1156.permutations pair_query0920.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1156 pair0920 1156 920 164 3 7 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1156 pair_query0920 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 35 26 198 3 12 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1355 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 15 26 98 2 23 4 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1375 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 35 20 98 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1757 ordered_query2365 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 15 20 198 3 14 6 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1777 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) )) scalar056_05)

theorem coefficient_1156_1110 :
    rowColumnCheck integerGrams directData pair1156 1110 = true :=
  row_decoded_column integerGrams directData pair1156 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair1110 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156
    pair1110 20 26 19 27 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1156.permutations pair_query1110.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1156 pair1110 1156 1110 164 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1156 pair_query1110
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 27 26 132 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1359 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    27 19 26 32 1 34 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1367 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1393 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 27 20 32 1 23 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1761 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0944 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 27 19 20 132 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1769 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1156_1156 :
    rowColumnCheck integerGrams directData pair1156 1156 = true :=
  row_decoded_column integerGrams directData pair1156 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1156 pair1156 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1156
    pair1156 20 26 20 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1156.permutations pair_query1156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1156 pair1156 1156 1156 164 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1156 pair_query1156 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 26 26 0 0 20 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26
    20 26 164 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1366 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 26 20 164 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1762
    ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 20 20 0 0 26 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1762 (by decide +kernel) )) scalar056_13)

theorem coefficient_1157_0030 :
    rowColumnCheck integerGrams directData pair1157 30 = true :=
  row_decoded_column integerGrams directData pair1157 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0030 20 27 0 30 0 0 0 0 0 pair_query1157.permutations pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0030 1157 30 32 1 14 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    0 30 27 6 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1340 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 0 27 38 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 30 20 38 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1809 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 0 20 6 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query0020 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0097 :
    rowColumnCheck integerGrams directData pair1157 97 = true :=
  row_decoded_column integerGrams directData pair1157 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0097 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0097 20 27 1 31 0 0 0 0 0 pair_query1157.permutations pair_query0097.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0097 1157 97 32 1 14 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0097 holo_map032 holo_dim1 holo_nums1 entry_holo1_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    1 31 27 14 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 31 1 27 46 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1371 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 31 20 46 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 1 20 14 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1840 ordered_query0087 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0163 :
    rowColumnCheck integerGrams directData pair1157 163 = true :=
  row_decoded_column integerGrams directData pair1157 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0163 20 27 2 32 0 0 0 0 0 pair_query1157.permutations pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0163 1157 163 32 1 14 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    2 32 27 142 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 32 2 27 174 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1372 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 32 20 174 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 2 20 142 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1841 ordered_query0154 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0228 :
    rowColumnCheck integerGrams directData pair1157 228 = true :=
  row_decoded_column integerGrams directData pair1157 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0228 20 27 3 33 0 0 0 0 0 pair_query1157.permutations pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0228 1157 228 32 1 14 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    3 33 27 134 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 33 3 27 166 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1373 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 33 20 166 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 3 20 134 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1842 ordered_query0221 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0292 :
    rowColumnCheck integerGrams directData pair1157 292 = true :=
  row_decoded_column integerGrams directData pair1157 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0292 20 27 4 34 0 0 0 0 0 pair_query1157.permutations pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0292 1157 292 32 1 14 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 34 27 2 1 14 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 4 27 34 1 24 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0964 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 34 20 34 1 14 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0594 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 4 20 2 1 24 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1843 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0964 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0535 :
    rowColumnCheck integerGrams directData pair1157 535 = true :=
  row_decoded_column integerGrams directData pair1157 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0535 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0535 20 27 8 35 0 0 0 0 0 pair_query1157.permutations pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0535 1157 535 32 1 14 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    8 35 27 66 2 19 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 35 8 27 98 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1375 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 35 20 98 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1817 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 8 20 66 2 23 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1844 ordered_query0556
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0762 :
    rowColumnCheck integerGrams directData pair1157 762 = true :=
  row_decoded_column integerGrams directData pair1157 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0762 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157 pair0762 20 27 12 36 0 0 0 0 0 pair_query1157.permutations pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1157 pair0762 1157 762 32 1 14 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    12 36 27 70 2 18 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 36 12 27 102 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1376 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 36 20 102 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1821 ordered_query2432 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 12 20 70 2 22 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query1845 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_1157_0959 :
    rowColumnCheck integerGrams directData pair1157 959 = true :=
  row_decoded_column integerGrams directData pair1157 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair0959 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair0959 20 27 16 23 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1157.permutations
    pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair0959 1157 959 32 1 14 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 23 27 4 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1356 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 16 27 36 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1363 ordered_query1099
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 23 20 36 2 21 20 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1825 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 16 20 4 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1832
    ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_1157_1010 :
    rowColumnCheck integerGrams directData pair1157 1010 = true :=
  row_decoded_column integerGrams directData pair1157 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1010 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair1010 20 27 17 24 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1157.permutations
    pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair1010 1157 1010 32 1 14 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 24 27 12 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1357 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 24 17 27 44 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1364 ordered_query1166 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 24 20 44 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1826 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 24 17 20 12 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1833 ordered_query1159 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1157_1060 :
    rowColumnCheck integerGrams directData pair1157 1060 = true :=
  row_decoded_column integerGrams directData pair1157 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1060 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair1060 20 27 18 25 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1157.permutations
    pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair1060 1157 1060 32 1 14 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 25 27 140 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1358 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 25 18 27 172 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1365 ordered_query1233 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 25 20 172 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1827 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 25 18 20 140 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1834 ordered_query1226 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1157_1109 :
    rowColumnCheck integerGrams directData pair1157 1109 = true :=
  row_decoded_column integerGrams directData pair1157 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1109 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair1109 20 27 19 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1157.permutations
    pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair1109 1157 1109 32 1 14 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1157 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 26 27 132 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1359 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 26 19 27 164 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1366 ordered_query1300 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 26 20 164 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1828 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 26 19 20 132 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1835 ordered_query1293 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1157_1157 :
    rowColumnCheck integerGrams directData pair1157 1157 = true :=
  row_decoded_column integerGrams directData pair1157 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1157 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1157
    pair1157 20 27 20 27 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1157.permutations pair_query1157.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1157 pair1157 1157 1157 32 1 14 14 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1157 pair_query1157 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 27 27 0 0 20 27 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27
    20 27 32 1 34 34 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1367 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1394 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 27 20 32 1 24 24 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query1829 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0984 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 27 20 20 0 0 27 20 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1829 (by decide +kernel) )) scalar065_14)

theorem coefficient_1157_1204 :
    rowColumnCheck integerGrams directData pair1157 1204 = true :=
  row_decoded_column integerGrams directData pair1157 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1157 pair1204 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1157 pair1204 20 27 21 28 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1157.permutations
    pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData pair1157 pair1204 1157 1204 32 1 14 15 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1157
    pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 28 27 64 1 34 25 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1361 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    28 21 27 96 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1368 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 28 20 96 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1830 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 28 21 20 64 1 35 24 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1837 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1424 (by decide +kernel) )) scalar065_13)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
