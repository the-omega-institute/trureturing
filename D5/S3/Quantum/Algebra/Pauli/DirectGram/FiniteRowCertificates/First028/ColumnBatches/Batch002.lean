/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch002.coefficient_1505_2276
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1505_2276 :
    rowColumnCheck integerGrams directData pair1505 2276 = true :=
  row_decoded_column integerGrams directData pair1505 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1505 pair2276 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1505 pair2276 28 35 65 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1505.permutations
    pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData pair1505 pair2276 1505 2276 2 1 15 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1505
    pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 65 66 35 84 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1941 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 66 65 35 86 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1942 ordered_query4390 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 65 66 28 86 3 6 13 18 1 1 (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2410 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 66 65 28 84 2 7 15 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2411 ordered_query4383
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211 (by decide +kernel) )) scalar065_12)

theorem coefficient_1506_0020 :
    rowColumnCheck integerGrams directData pair1506 20 = true :=
  row_decoded_column integerGrams directData pair1506 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0020 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1506
    pair0020 28 36 0 20 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1506.permutations pair_query0020.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1506 pair0020 1506 20 6 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1506 pair_query0020 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 20 36 102 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1876
    ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 0 36 96 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1896 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 20 28 96 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2412
    ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 0 28 102 2 27 0 28
    1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2432 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1506_0274 :
    rowColumnCheck integerGrams directData pair1506 274 = true :=
  row_decoded_column integerGrams directData pair1506 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0274 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair0274 28 36 4 16 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1506.permutations
    pair_query0274.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair0274 1506 274 6 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query0274 holo_map006 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 16 36 98 2 18 20 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1880 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 16 4 36 100 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1892 ordered_query0304
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 16 28 100 2 19 24 28 (-1) (-1)
    (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2416 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 4 28 98 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2428
    ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_1506_0337 :
    rowColumnCheck integerGrams directData pair1506 337 = true :=
  row_decoded_column integerGrams directData pair1506 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0337 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair0337 28 36 5 17 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1506.permutations
    pair_query0337.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair0337 1506 337 6 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query0337 holo_map006 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 17 36 106 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1881 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 17 5 36 108 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1893 ordered_query0371 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 5 17 28 108 3 13 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2417 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 17 5 28 106 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2429 ordered_query0363 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_1506_0399 :
    rowColumnCheck integerGrams directData pair1506 399 = true :=
  row_decoded_column integerGrams directData pair1506 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0399 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair0399 28 36 6 18 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1506.permutations
    pair_query0399.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair0399 1506 399 6 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query0399 holo_map006 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 18 36 234 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1882 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 18 6 36 236 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1894 ordered_query0438 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 18 28 236 3 13 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2418 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 18 6 28 234 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2430 ordered_query0430 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_1506_0460 :
    rowColumnCheck integerGrams directData pair1506 460 = true :=
  row_decoded_column integerGrams directData pair1506 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0460 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair0460 28 36 7 19 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1506.permutations
    pair_query0460.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair0460 1506 460 6 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query0460 holo_map006 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 19 36 226 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1883 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 19 7 36 228 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1895 ordered_query0505 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 19 28 228 3 13 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2419 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 19 7 28 226 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2431 ordered_query0497 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_1506_0522 :
    rowColumnCheck integerGrams directData pair1506 522 = true :=
  row_decoded_column integerGrams directData pair1506 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0522 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1506 pair0522 28 36 8 22 0 0 0 0 0 pair_query1506.permutations pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1506 pair0522 1506 522 6 2 12 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1506 pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8
    22 36 34 1 15 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0626 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 22 8 36 36 2 22 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1898 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 22 28 36 2 19 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query1502
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 8 28 34 1 36 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2434 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1445 (by decide +kernel) )) scalar065_10)

theorem coefficient_1506_0747 :
    rowColumnCheck integerGrams directData pair1506 747 = true :=
  row_decoded_column integerGrams directData pair1506 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair0747 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1506 pair0747 28 36 12 21 0 0 0 0 0 pair_query1506.permutations pair_query0747.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1506 pair0747 1506 747 6 2 12 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1506 pair_query0747 holo_map006 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12
    21 36 38 2 18 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 21 12 36 32 1 25 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 21 28 32 1 16 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2424 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0675 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 12 28 38 2 27 9 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2433 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1506_1299 :
    rowColumnCheck integerGrams directData pair1506 1299 = true :=
  row_decoded_column integerGrams directData pair1506 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair1299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1506 pair1299 28 36 23 34 0 0 0 0 0 pair_query1506.permutations pair_query1299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1506 pair1299 1506 1299 6 2 12 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1506 pair_query1299 holo_map006 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    23 34 36 68 1 15 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0626 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 34 23 36 66 2 22 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 34 28 66 2 25 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2435 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 23 28 68 1 36 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2446 ordered_query1569 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1445 (by decide +kernel) )) scalar065_10)

theorem coefficient_1506_1461 :
    rowColumnCheck integerGrams directData pair1506 1461 = true :=
  row_decoded_column integerGrams directData pair1506 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair1461 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1506 pair1461 28 36 27 30 0 0 0 0 0 pair_query1506.permutations pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1506 pair1461 1506 1461 6 2 12 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1506 pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    27 30 36 64 1 25 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1006 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 30 27 36 70 2 21 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 30 28 70 2 27 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2439 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 27 28 64 1 16 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2442 ordered_query1837
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1506_1506 :
    rowColumnCheck integerGrams directData pair1506 1506 = true :=
  row_decoded_column integerGrams directData pair1506 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair1506 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1506
    pair1506 28 36 28 36 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1506.permutations pair_query1506.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1506 pair1506 1506 1506 6 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1506 pair_query1506 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 36 36 0 0 28 36 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1912 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36
    28 36 6 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1912 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 36 28 6 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2440
    ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 28 28 0 0 36 28 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2448 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2440 (by decide +kernel) )) scalar056_15)

theorem coefficient_1506_1543 :
    rowColumnCheck integerGrams directData pair1506 1543 = true :=
  row_decoded_column integerGrams directData pair1506 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair1543 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1506 pair1543 28 36 29 35 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1506.permutations
    pair_query1543.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair1543 1506 1543 6 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query1543 holo_map006 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 35 36 4 1 25 26 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query1905 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    35 29 36 2 1 25 26 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1911 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 35 28 2 1 36 35 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1475 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 35 29 28 4 1 36 35 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2447 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1475 (by decide +kernel) )) scalar056_11)

theorem coefficient_1506_1930 :
    rowColumnCheck integerGrams directData pair1506 1930 = true :=
  row_decoded_column integerGrams directData pair1506 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair1930 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair1930 28 36 41 44 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1506.permutations
    pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair1930 1506 1930 6 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 41 44 36 99 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1917 ordered_query2984 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 41 36 101 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1920 ordered_query2783
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 41 44 28 101 3 4 13 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2453 ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 44 41 28 99 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2456
    ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1506_2145 :
    rowColumnCheck integerGrams directData pair1506 2145 = true :=
  row_decoded_column integerGrams directData pair1506 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair2145 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair2145 28 36 51 54 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1506.permutations
    pair_query2145.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair2145 1506 2145 6 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query2145 holo_map006 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 51 54 36 115 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1927 ordered_query3654 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 54 51 36 117 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1930 ordered_query3453
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 51 54 28 117 3 4 13 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2463 ordered_query3646 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 54 51 28 115 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2466 ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1506_2260 :
    rowColumnCheck integerGrams directData pair1506 2260 = true :=
  row_decoded_column integerGrams directData pair1506 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1506 pair2260 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1506 pair2260 28 36 61 64 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1506.permutations
    pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData pair1506 pair2260 1506 2260 6 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1506
    pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 61 64 36 114 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1937 ordered_query4324 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 64 61 36 116 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1940 ordered_query4123
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 61 64 28 116 3 4 13 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2473 ordered_query4316 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 64 61 28 114 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2476 ordered_query4115 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1507_0545 :
    rowColumnCheck integerGrams directData pair1507 545 = true :=
  row_decoded_column integerGrams directData pair1507 pair0545 545 pair_query0545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair0545 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507
    pair0545 28 37 8 45 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1507.permutations pair_query0545.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1507 pair0545 1507 545 103 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1507 pair_query0545 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 45 37 34 1 15 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1884 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45
    8 37 69 2 6 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1921 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 45 28 69 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2487 ordered_query3043 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 8 28 34 1 7 5 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2524 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0285 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1507_1222 :
    rowColumnCheck integerGrams directData pair1507 1222 = true :=
  row_decoded_column integerGrams directData pair1507 pair1222 1222 pair_query1222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair1222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507 pair1222 28 37 21 46 0 0 0 0 0 pair_query1507.permutations pair_query1222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1507 pair1222 1507 1222 103 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1507 pair_query1222 holo_map103 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    21 46 37 32 1 25 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1017 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 46 21 37 71 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1922 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 46 28 71 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2500 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 21 28 32 1 7 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0315 (by decide +kernel) )) scalar065_10)

theorem coefficient_1507_1307 :
    rowColumnCheck integerGrams directData pair1507 1307 = true :=
  row_decoded_column integerGrams directData pair1507 pair1307 1307 pair_query1307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair1307 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507
    pair1307 28 37 23 42 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1507.permutations pair_query1307.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1507 pair1307 1507 1307 103 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1507 pair_query1307 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 42 37 68 1 15 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1899 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 42 23 37 35 2 6 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 23 42 28 35 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2502
    ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 23 28 68 1 7 5 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0285
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1507_1474 :
    rowColumnCheck integerGrams directData pair1507 1474 = true :=
  row_decoded_column integerGrams directData pair1507 pair1474 1474 pair_query1474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair1474 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507 pair1474 28 37 27 43 0 0 0 0 0 pair_query1507.permutations pair_query1474.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1507 pair1474 1507 1474 103 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1507 pair_query1474 holo_map103 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    27 43 37 64 1 25 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 43 27 37 39 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1919 ordered_query1846 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 27 43 28 39 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2506 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 27 28 64 1 7 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1837 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0315 (by decide +kernel) )) scalar065_10)

theorem coefficient_1507_1507 :
    rowColumnCheck integerGrams directData pair1507 1507 = true :=
  row_decoded_column integerGrams directData pair1507 pair1507 1507 pair_query1507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair1507 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1507 pair1507 28 37 28 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1507.permutations
    pair_query1507.permutations (row_hnum_of_cached_queries integerGrams directData pair1507 pair1507 1507 1507 103 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1507
    pair_query1507 holo_map103 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 37 37 0 0 28 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1904 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1913 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 37 28 37 103 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1913 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 28 37 28 103 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2507 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 28 28 0 0 37 28 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2507 (by decide +kernel) )) scalar036_03)

theorem coefficient_1507_1549 :
    rowColumnCheck integerGrams directData pair1507 1549 = true :=
  row_decoded_column integerGrams directData pair1507 pair1549 1549 pair_query1549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair1549 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507 pair1549 28 37 29 41 0 0 0 0 0 pair_query1507.permutations pair_query1549.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1507 pair1549 1507 1549 103 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1507 pair_query1549 holo_map103 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    29 41 37 4 1 25 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 41 29 37 99 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1917 ordered_query1980 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 29 41 28 99 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2508 ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 29 28 4 1 7 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query1971 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0315 (by decide +kernel) )) scalar065_10)

theorem coefficient_1507_1759 :
    rowColumnCheck integerGrams directData pair1507 1759 = true :=
  row_decoded_column integerGrams directData pair1507 pair1759 1759 pair_query1759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair1759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507 pair1759 28 37 35 44 0 0 0 0 0 pair_query1507.permutations pair_query1759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1507 pair1759 1507 1759 103 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1507 pair_query1759 holo_map103 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    35 44 37 2 1 25 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 35 37 101 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1920 ordered_query2382 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 35 44 28 101 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2514 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 44 35 28 2 1 7 35 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2523 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0315 (by decide +kernel) )) scalar065_10)

theorem coefficient_1507_2171 :
    rowColumnCheck integerGrams directData pair1507 2171 = true :=
  row_decoded_column integerGrams directData pair1507 pair2171 2171 pair_query2171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair2171 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507 pair2171 28 37 52 65 0 0 0 0 0 pair_query1507.permutations pair_query2171.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1507 pair2171 1507 2171 103 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1507 pair_query2171 holo_map103 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52
    65 37 51 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1928 ordered_query4392 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 65 52 37 84 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1941 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 65 28 84 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2531 ordered_query4383
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 65 52 28 51 2 20 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2544 ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1507_2207 :
    rowColumnCheck integerGrams directData pair1507 2207 = true :=
  row_decoded_column integerGrams directData pair1507 pair2207 2207 pair_query2207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair2207 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1507 pair2207 28 37 55 62 0 0 0 0 0 pair_query1507.permutations pair_query2207.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1507 pair2207 1507 2207 103 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1507 pair_query2207 holo_map103 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55
    62 37 85 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1931 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 62 55 37 50 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1938 ordered_query3722 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 55 62 28 50 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2534 ordered_query4182
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 55 28 85 2 20 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2541 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1508_0603 :
    rowColumnCheck integerGrams directData pair1508 603 = true :=
  row_decoded_column integerGrams directData pair1508 pair0603 603 pair_query0603.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1508 pair0603 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1508
    pair0603 28 38 9 45 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1508.permutations pair_query0603.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1508 pair0603 1508 603 111 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1508 pair_query0603 holo_map111
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 45 38 42 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1885 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 9 38 69 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1921 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 9 45 28 69 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2555 ordered_query3043 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 9 28 42 2 5 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2591 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1508_1350 :
    rowColumnCheck integerGrams directData pair1508 1350 = true :=
  row_decoded_column integerGrams directData pair1508 pair1350 1350 pair_query1350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1508 pair1350 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1508
    pair1350 28 38 24 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1508.permutations pair_query1350.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1508 pair1350 1508 1350 111 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1508 pair_query1350 holo_map111
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 42 38 76 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1900 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 42 24 38 35 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1646 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 24 42 28 35 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2570
    ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 24 28 76 2 5 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2588 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1508_1508 :
    rowColumnCheck integerGrams directData pair1508 1508 = true :=
  row_decoded_column integerGrams directData pair1508 pair1508 1508 pair_query1508.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1508 pair1508 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1508
    pair1508 28 38 28 38 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1508.permutations pair_query1508.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1508 pair1508 1508 1508 111 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1508 pair_query1508 holo_map111
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 38 38 0 0 28 38 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1914 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 38
    28 38 111 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1914 ordered_query1914 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 28 38 28 111 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2574
    ordered_query2574 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 28 28 0 0 38 28 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2584 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2574 (by decide +kernel) )) scalar036_04)

theorem coefficient_1509_0660 :
    rowColumnCheck integerGrams directData pair1509 660 = true :=
  row_decoded_column integerGrams directData pair1509 pair0660 660 pair_query0660.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1509 pair0660 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1509
    pair0660 28 39 10 45 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1509.permutations pair_query0660.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1509 pair0660 1509 660 239 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1509 pair_query0660 holo_map239
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 45 39 170 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1886 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 10 39 69 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1921 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 10 45 28 69 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2623 ordered_query3043 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 10 28 170 2 5 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2658 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1509_1392 :
    rowColumnCheck integerGrams directData pair1509 1392 = true :=
  row_decoded_column integerGrams directData pair1509 pair1392 1392 pair_query1392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1509 pair1392 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1509
    pair1392 28 39 25 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1509.permutations pair_query1392.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1509 pair1392 1509 1392 239 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1509 pair_query1392 holo_map239
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 42 39 204 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1901 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 42 25 39 35 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1714 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 25 42 28 35 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2638
    ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 25 28 204 2 5 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2655 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1509_1509 :
    rowColumnCheck integerGrams directData pair1509 1509 = true :=
  row_decoded_column integerGrams directData pair1509 pair1509 1509 pair_query1509.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1509 pair1509 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1509
    pair1509 28 39 28 39 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1509.permutations pair_query1509.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1509 pair1509 1509 1509 239 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1509 pair_query1509 holo_map239
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 39 39 0 0 28 39 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1915 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 39
    28 39 239 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1915 ordered_query1915 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 28 39 28 239 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2641
    ordered_query2641 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 28 28 0 0 39 28 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2652 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2641 (by decide +kernel) )) scalar036_04)

theorem coefficient_1510_0716 :
    rowColumnCheck integerGrams directData pair1510 716 = true :=
  row_decoded_column integerGrams directData pair1510 pair0716 716 pair_query0716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1510 pair0716 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1510
    pair0716 28 40 11 45 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1510.permutations pair_query0716.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1510 pair0716 1510 716 231 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1510 pair_query0716 holo_map231
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 45 40 162 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1887 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 11 40 69 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1921 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0172
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 45 28 69 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2691 ordered_query3043 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 11 28 162 2 5 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2725 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1510_1433 :
    rowColumnCheck integerGrams directData pair1510 1433 = true :=
  row_decoded_column integerGrams directData pair1510 pair1433 1433 pair_query1433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1510 pair1433 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1510
    pair1433 28 40 26 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1510.permutations pair_query1433.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1510 pair1433 1510 1433 231 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1510 pair_query1433 holo_map231
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 42 40 196 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1902 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 42 26 40 35 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1782 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 26 42 28 35 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2706
    ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 26 28 196 2 5 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2722 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1510_1510 :
    rowColumnCheck integerGrams directData pair1510 1510 = true :=
  row_decoded_column integerGrams directData pair1510 pair1510 1510 pair_query1510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1510 pair1510 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1510
    pair1510 28 40 28 40 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1510.permutations pair_query1510.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1510 pair1510 1510 1510 231 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1510 pair_query1510 holo_map231
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 40 40 0 0 28 40 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1916 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 40
    28 40 231 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1916 ordered_query1916 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 28 40 28 231 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2708
    ordered_query2708 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 28 28 0 0 40 28 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2720 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2708 (by decide +kernel) )) scalar036_04)

theorem coefficient_1511_0771 :
    rowColumnCheck integerGrams directData pair1511 771 = true :=
  row_decoded_column integerGrams directData pair1511 pair0771 771 pair_query0771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair0771 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511 pair0771 28 41 12 45 0 0 0 0 0 pair_query1511.permutations pair_query0771.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1511 pair0771 1511 771 99 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1511 pair_query0771 holo_map099 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    12 45 41 38 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 45 12 41 69 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1921 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 45 28 69 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 12 28 38 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2792 ordered_query0832 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1511_1267 :
    rowColumnCheck integerGrams directData pair1511 1267 = true :=
  row_decoded_column integerGrams directData pair1511 pair1267 1267 pair_query1267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1267 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511
    pair1267 28 41 22 46 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1511.permutations pair_query1267.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1511 pair1267 1511 1267 99 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1267
    holo_map099 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 46 41 36 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 46 22 41 71 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1922 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 46 28 71 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2769 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    46 22 28 36 2 5 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2793 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) )) scalar056_06)

theorem coefficient_1511_1308 :
    rowColumnCheck integerGrams directData pair1511 1308 = true :=
  row_decoded_column integerGrams directData pair1511 pair1308 1308 pair_query1308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1308 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511 pair1308 28 41 23 43 0 0 0 0 0 pair_query1511.permutations pair_query1308.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1511 pair1308 1511 1308 99 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1308 holo_map099 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    23 43 41 68 1 15 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0637 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 43 23 41 39 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1919 ordered_query1582 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 23 43 28 39 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2770 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 23 28 68 1 27 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query1569 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1085 (by decide +kernel) )) scalar065_10)

theorem coefficient_1511_1473 :
    rowColumnCheck integerGrams directData pair1511 1473 = true :=
  row_decoded_column integerGrams directData pair1511 pair1473 1473 pair_query1473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1473 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511
    pair1473 28 41 27 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1511.permutations pair_query1473.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1511 pair1473 1511 1473 99 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1473
    holo_map099 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 42 41 64 1 25 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1903 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    42 27 41 35 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1850 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 27 42 28 35 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2774 ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 42 27 28 64 1 37 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2789 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1515 (by decide +kernel) )) scalar036_01)

theorem coefficient_1511_1511 :
    rowColumnCheck integerGrams directData pair1511 1511 = true :=
  row_decoded_column integerGrams directData pair1511 pair1511 1511 pair_query1511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1511 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511
    pair1511 28 41 28 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1511.permutations pair_query1511.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1511 pair1511 1511 1511 99 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1511 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 41 41 0 0 28 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1917 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 41
    28 41 99 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1917 ordered_query1917 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 28 41 28 99 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2775
    ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 28 28 0 0 41 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2775 (by decide +kernel) )) scalar056_13)

theorem coefficient_1511_1545 :
    rowColumnCheck integerGrams directData pair1511 1545 = true :=
  row_decoded_column integerGrams directData pair1511 pair1545 1545 pair_query1545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1545 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511 pair1545 28 41 29 37 0 0 0 0 0 pair_query1511.permutations pair_query1545.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1511 pair1545 1511 1545 99 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1545 holo_map099 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    29 37 41 4 1 25 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1007 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 37 29 41 103 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query1984 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 29 37 28 103 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2776 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 29 28 4 1 17 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query1971 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0715 (by decide +kernel) )) scalar065_10)

theorem coefficient_1511_1790 :
    rowColumnCheck integerGrams directData pair1511 1790 = true :=
  row_decoded_column integerGrams directData pair1511 pair1790 1790 pair_query1790.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1790 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1511 pair1790 28 41 36 44 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1511.permutations
    pair_query1790.permutations (row_hnum_of_cached_queries integerGrams directData pair1511 pair1790 1511 1790 99 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1511
    pair_query1790 holo_map099 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 44 41 6 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1912 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    44 36 41 101 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1920 ordered_query2453 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 36 44 28 101 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2783 ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 44 36 28 6 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2791 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) )) scalar056_02)

theorem coefficient_1511_2185 :
    rowColumnCheck integerGrams directData pair1511 2185 = true :=
  row_decoded_column integerGrams directData pair1511 pair2185 2185 pair_query2185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair2185 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1511
    pair2185 28 41 53 65 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1511.permutations pair_query2185.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1511 pair2185 1511 2185 99 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1511 pair_query2185 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 53 65 41 55 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1929 ordered_query4396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 65 53 41 84 2 6 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1941 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 65 28 84 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2800
    ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 65 53 28 55 3 14 10
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2812 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1511_2208 :
    rowColumnCheck integerGrams directData pair1511 2208 = true :=
  row_decoded_column integerGrams directData pair1511 pair2208 2208 pair_query2208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair2208 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1511 pair2208 28 41 55 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1511.permutations
    pair_query2208.permutations (row_hnum_of_cached_queries integerGrams directData pair1511 pair2208 1511 2208 99 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1511
    pair_query2208 holo_map099 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 63 41 85 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1931 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    63 55 41 54 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1939 ordered_query3726 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 55 63 28 54 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2802 ordered_query4249 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 63 55 28 85 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2810 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) )) scalar056_02)

theorem coefficient_1512_0045 :
    rowColumnCheck integerGrams directData pair1512 45 = true :=
  row_decoded_column integerGrams directData pair1512 pair0045 45 pair_query0045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair0045 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1512 pair0045 28 42 0 45 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1512.permutations
    pair_query0045.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair0045 1512 45 35 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query0045 holo_map035 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 45 42 102 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1876 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    45 0 42 69 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1921 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 45 28 69 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2814
    ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 0 28 102 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2859 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_1512_0982 :
    rowColumnCheck integerGrams directData pair1512 982 = true :=
  row_decoded_column integerGrams directData pair1512 pair0982 982 pair_query0982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair0982 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1512 pair0982 28 42 16 46 0 0 0 0 0 pair_query1512.permutations pair_query0982.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1512 pair0982 1512 982 35 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1512 pair_query0982 holo_map035 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    16 46 42 100 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 46 16 42 71 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1922 ordered_query1114 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 16 46 28 71 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2830 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 46 16 28 100 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2860 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1512_1302 :
    rowColumnCheck integerGrams directData pair1512 1302 = true :=
  row_decoded_column integerGrams directData pair1512 pair1302 1302 pair_query1302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1302 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1512 pair1302 28 42 23 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1512.permutations
    pair_query1302.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair1302 1512 1302 35 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query1302 holo_map035 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 37 42 68 1 15 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1899 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0607 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    37 23 42 103 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1913 ordered_query1583 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 23 37 28 103 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2837
    ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 23 28 68 1 17 5 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2851 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0685
    (by decide +kernel) )) scalar063_03)

theorem coefficient_1512_1346 :
    rowColumnCheck integerGrams directData pair1512 1346 = true :=
  row_decoded_column integerGrams directData pair1512 pair1346 1346 pair_query1346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1346 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1512 pair1346 28 42 24 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1512.permutations
    pair_query1346.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair1346 1512 1346 35 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query1346 holo_map035 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 38 42 76 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1900 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    38 24 42 111 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1914 ordered_query1650 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 24 38 28 111 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2838
    ordered_query2574 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 24 28 76 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2852 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1512_1389 :
    rowColumnCheck integerGrams directData pair1512 1389 = true :=
  row_decoded_column integerGrams directData pair1512 pair1389 1389 pair_query1389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1389 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1512 pair1389 28 42 25 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1512.permutations
    pair_query1389.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair1389 1512 1389 35 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query1389 holo_map035 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 39 42 204 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1901 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    39 25 42 239 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1915 ordered_query1717 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 25 39 28 239 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2839
    ordered_query2641 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 25 28 204 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2853 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1512_1431 :
    rowColumnCheck integerGrams directData pair1512 1431 = true :=
  row_decoded_column integerGrams directData pair1512 pair1431 1431 pair_query1431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1431 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1512 pair1431 28 42 26 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1512.permutations
    pair_query1431.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair1431 1512 1431 35 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query1431 holo_map035 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 40 42 196 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1902 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    40 26 42 231 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1916 ordered_query1784 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 26 40 28 231 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2840
    ordered_query2708 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 26 28 196 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2854 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1512_1472 :
    rowColumnCheck integerGrams directData pair1512 1472 = true :=
  row_decoded_column integerGrams directData pair1512 pair1472 1472 pair_query1472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1472 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1512 pair1472 28 42 27 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1512.permutations
    pair_query1472.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair1472 1512 1472 35 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query1472 holo_map035 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 41 42 64 1 25 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1903 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 41 27 42 99 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1917 ordered_query1851 mixed_map099
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 27 41 28 99 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2841 ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 41 27 28 64 1 27 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2855 ordered_query1837 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1115 (by decide +kernel) )) scalar063_00)

theorem coefficient_1512_1512 :
    rowColumnCheck integerGrams directData pair1512 1512 = true :=
  row_decoded_column integerGrams directData pair1512 pair1512 1512 pair_query1512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1512 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1512
    pair1512 28 42 28 42 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1512.permutations pair_query1512.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1512 pair1512 1512 1512 35 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1512 pair_query1512 holo_map035
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 42 42 0 0 28 42 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1918 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 42
    28 42 35 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1918 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 28 42 28 35 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2842 ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 42 28 28 0 0 42 28 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2856 ordered_query1904 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2842 (by decide +kernel) )) scalar063_06)

theorem coefficient_1512_1551 :
    rowColumnCheck integerGrams directData pair1512 1551 = true :=
  row_decoded_column integerGrams directData pair1512 pair1551 1551 pair_query1551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1551 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1512 pair1551 28 42 29 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1512.permutations
    pair_query1551.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair1551 1512 1551 35 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query1551 holo_map035 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 43 42 4 1 25 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1905 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    43 29 42 39 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1919 ordered_query1985 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 29 43 28 39 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2843
    ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 29 28 4 1 27 35 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2857 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1115
    (by decide +kernel) )) scalar063_00)

theorem coefficient_1512_1589 :
    rowColumnCheck integerGrams directData pair1512 1589 = true :=
  row_decoded_column integerGrams directData pair1512 pair1589 1589 pair_query1589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair1589 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1512 pair1589 28 42 30 44 0 0 0 0 0 pair_query1512.permutations pair_query1589.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1512 pair1589 1512 1589 35 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1512 pair_query1589 holo_map035 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    30 44 42 70 2 21 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 30 42 101 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1920 ordered_query2052 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 30 44 28 101 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2844 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 30 28 70 2 5 24 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2858 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1512_2086 :
    rowColumnCheck integerGrams directData pair1512 2086 = true :=
  row_decoded_column integerGrams directData pair1512 pair2086 2086 pair_query2086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair2086 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1512 pair2086 28 42 47 65 0 0 0 0 0 pair_query1512.permutations pair_query2086.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1512 pair2086 1512 2086 35 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1512 pair_query2086 holo_map035 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    47 65 42 119 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1923 ordered_query4397 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 65 47 42 84 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1941 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 65 28 84 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2861 ordered_query4383
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 65 47 28 119 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2879 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1512_2199 :
    rowColumnCheck integerGrams directData pair1512 2199 = true :=
  row_decoded_column integerGrams directData pair1512 pair2199 2199 pair_query2199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair2199 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1512
    pair2199 28 42 54 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1512.permutations pair_query2199.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1512 pair2199 1512 2199 35 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1512 pair_query2199 holo_map035
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 54 66 42 117 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1930 ordered_query4464 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 66
    54 42 86 3 5 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1942 ordered_query3660 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 54 66 28 86 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2868 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 66 54 28 117 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2880 ordered_query3646 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_1512_2202 :
    rowColumnCheck integerGrams directData pair1512 2202 = true :=
  row_decoded_column integerGrams directData pair1512 pair2202 2202 pair_query2202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair2202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1512 pair2202 28 42 55 57 0 0 0 0 0 pair_query1512.permutations pair_query2202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1512 pair2202 1512 2202 35 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1512 pair_query2202 holo_map035 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    55 57 42 85 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1931 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 57 55 42 118 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1933 ordered_query3727 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 55 57 28 118 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2869 ordered_query3847
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 55 28 85 2 21 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2871 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )) scalar065_10)

theorem coefficient_1512_2220 :
    rowColumnCheck integerGrams directData pair1512 2220 = true :=
  row_decoded_column integerGrams directData pair1512 pair2220 2220 pair_query2220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1512 pair2220 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1512 pair2220 28 42 56 64 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1512.permutations
    pair_query2220.permutations (row_hnum_of_cached_queries integerGrams directData pair1512 pair2220 1512 2220 35 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1512
    pair_query2220 holo_map035 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 56 64 42 87 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1932 ordered_query4330 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    64 56 42 116 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1940 ordered_query3794 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 56 64 28 116 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2870 ordered_query4316 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 64 56 28 87 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2878 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_1513_0303 :
    rowColumnCheck integerGrams directData pair1513 303 = true :=
  row_decoded_column integerGrams directData pair1513 pair0303 303 pair_query0303.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair0303 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513 pair0303 28 43 4 45 0 0 0 0 0 pair_query1513.permutations pair_query0303.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1513 pair0303 1513 303 39 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1513 pair_query0303 holo_map039 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 45
    43 98 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 45 4 43 69 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1921 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 45 28 69 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 4 28 98 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2926 ordered_query0296 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1513_1176 :
    rowColumnCheck integerGrams directData pair1513 1176 = true :=
  row_decoded_column integerGrams directData pair1513 pair1176 1176 pair_query1176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair1176 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1513 pair1176 28 43 20 46 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1513.permutations
    pair_query1176.permutations (row_hnum_of_cached_queries integerGrams directData pair1513 pair1176 1513 1176 39 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1513
    pair_query1176 holo_map039 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 46 43 96 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 46 20 43 71 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1922 ordered_query1383 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 46 28 71 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2901 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    46 20 28 96 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2927 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) )) scalar056_02)

theorem coefficient_1513_1306 :
    rowColumnCheck integerGrams directData pair1513 1306 = true :=
  row_decoded_column integerGrams directData pair1513 pair1306 1306 pair_query1306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair1306 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513 pair1306 28 43 23 41 0 0 0 0 0 pair_query1513.permutations pair_query1306.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1513 pair1306 1513 1306 39 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1513 pair_query1306 holo_map039 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23
    41 43 68 1 15 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0627 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 41 23 43 99 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1917 ordered_query1584 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 23 41 28 99 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2904 ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 23 28 68 1 37 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query1569 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1485 (by decide +kernel) )) scalar065_10)

theorem coefficient_1513_1468 :
    rowColumnCheck integerGrams directData pair1513 1468 = true :=
  row_decoded_column integerGrams directData pair1513 pair1468 1468 pair_query1468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair1468 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513 pair1468 28 43 27 37 0 0 0 0 0 pair_query1513.permutations pair_query1468.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1513 pair1468 1513 1468 39 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1513 pair_query1468 holo_map039 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27
    37 43 64 1 25 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1007 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 37 27 43 103 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query1852 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 27 37 28 103 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2908 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 27 28 64 1 17 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query1837
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0715 (by decide +kernel) )) scalar065_10)

theorem coefficient_1513_1513 :
    rowColumnCheck integerGrams directData pair1513 1513 = true :=
  row_decoded_column integerGrams directData pair1513 pair1513 1513 pair_query1513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair1513 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513
    pair1513 28 43 28 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1513.permutations pair_query1513.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1513 pair1513 1513 1513 39 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1513 pair_query1513 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 43 43 0 0 28 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1919 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 43
    28 43 39 3 3 3 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1919 ordered_query1919 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 28 43 28 39 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2909
    ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 28 28 0 0 43 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2909 (by decide +kernel) )) scalar056_13)

theorem coefficient_1513_1550 :
    rowColumnCheck integerGrams directData pair1513 1550 = true :=
  row_decoded_column integerGrams directData pair1513 pair1550 1550 pair_query1550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair1550 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513
    pair1550 28 43 29 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1513.permutations pair_query1550.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1513 pair1550 1513 1550 39 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1513 pair_query1550 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 42 43 4 1 25 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1905 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 42 29 43 35 2 6 7 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1986 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 29 42 28 35 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2910
    ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 29 28 4 1 37 35 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2923 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1515
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1513_1727 :
    rowColumnCheck integerGrams directData pair1513 1727 = true :=
  row_decoded_column integerGrams directData pair1513 pair1727 1727 pair_query1727.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair1727 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513
    pair1727 28 43 34 44 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1513.permutations pair_query1727.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1513 pair1727 1513 1727 39 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1513 pair_query1727 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 44 43 66 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1910 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 44 34 43 101 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1920 ordered_query2321 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 34 44 28 101 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2915
    ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 34 28 66 2 5 27 28
    1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2925 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1513_2156 :
    rowColumnCheck integerGrams directData pair1513 2156 = true :=
  row_decoded_column integerGrams directData pair1513 pair2156 2156 pair_query2156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair2156 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1513 pair2156 28 43 51 65 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1513.permutations
    pair_query2156.permutations (row_hnum_of_cached_queries integerGrams directData pair1513 pair2156 1513 2156 39 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1513
    pair_query2156 holo_map039 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 51 65 43 115 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1927 ordered_query4398 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 65 51 43 84 2 6 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1941 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 65 28 84 2 27 15 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2932 ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 65 51 28 115 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2946 ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_1513_2206 :
    rowColumnCheck integerGrams directData pair1513 2206 = true :=
  row_decoded_column integerGrams directData pair1513 pair2206 2206 pair_query2206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1513 pair2206 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1513
    pair2206 28 43 55 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1513.permutations pair_query2206.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1513 pair2206 1513 2206 39 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1513 pair_query2206 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 61 43 85 2 6 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1931 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 61 55 43 114 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1937 ordered_query3728 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 55 61 28 114 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2936
    ordered_query4115 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 55 28 85 2 23 15
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1514_0546 :
    rowColumnCheck integerGrams directData pair1514 546 = true :=
  row_decoded_column integerGrams directData pair1514 pair0546 546 pair_query0546.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair0546 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514 pair0546 28 44 8 46 0 0 0 0 0 pair_query1514.permutations pair_query0546.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1514 pair0546 1514 546 101 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1514 pair_query0546 holo_map101 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    8 46 44 34 1 15 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0637 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 46 8 44 71 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1922 ordered_query0580 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 8 46 28 71 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2956 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 8 28 34 1 27 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2994 ordered_query0564
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1085 (by decide +kernel) )) scalar065_10)

theorem coefficient_1514_1221 :
    rowColumnCheck integerGrams directData pair1514 1221 = true :=
  row_decoded_column integerGrams directData pair1514 pair1221 1221 pair_query1221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair1221 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514
    pair1221 28 44 21 45 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1514.permutations pair_query1221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1514 pair1221 1514 1221 101 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1514 pair_query1221
    holo_map101 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 45 44 32 1 25 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1897 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1027 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 45 21 44 69 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1921 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 45 28 69 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2969 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    45 21 28 32 1 37 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2993 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1515 (by decide +kernel) )) scalar036_01)

theorem coefficient_1514_1514 :
    rowColumnCheck integerGrams directData pair1514 1514 = true :=
  row_decoded_column integerGrams directData pair1514 pair1514 1514 pair_query1514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair1514 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514
    pair1514 28 44 28 44 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1514.permutations pair_query1514.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1514 pair1514 1514 1514 101 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1514 pair_query1514 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 44 44 0 0 28 44 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1920 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 44
    28 44 101 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1920 ordered_query1920 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 28 44 28 101 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query2976 ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 44 28 28 0 0 44 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2992 ordered_query1904 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2976 (by decide +kernel) )) scalar056_13)

theorem coefficient_1514_1587 :
    rowColumnCheck integerGrams directData pair1514 1587 = true :=
  row_decoded_column integerGrams directData pair1514 pair1587 1587 pair_query1587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair1587 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514 pair1587 28 44 30 42 0 0 0 0 0 pair_query1514.permutations pair_query1587.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1514 pair1587 1514 1587 101 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1514 pair_query1587 holo_map101 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    30 42 44 70 2 21 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 42 30 44 35 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1918 ordered_query2054 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 30 42 28 35 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2978 ordered_query2842
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 30 28 70 2 14 24 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2990 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
