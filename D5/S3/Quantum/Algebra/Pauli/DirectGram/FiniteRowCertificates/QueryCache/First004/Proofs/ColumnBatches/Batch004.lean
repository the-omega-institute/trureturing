/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch004.coefficient_0278_1465
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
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

theorem coefficient_0278_1465 :
    rowColumnCheck integerGrams directData pair0278 1465 = true :=
  row_decoded_column integerGrams directData pair0278 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1465 4 20 27 34 0 0 0 0 0 pair_query0278.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1465 278 1465 2 1 4 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    34 20 34 1 4 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 27 20 32 1 4 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 34 4 32 1 34 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 27 4 34 1 24 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1374 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0974 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_1505 :
    rowColumnCheck integerGrams directData pair0278 1505 = true :=
  row_decoded_column integerGrams directData pair0278 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1505 4 20 28 35 0 0 0 0 0 pair_query0278.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1505 278 1505 2 1 4 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28
    35 20 98 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 28 20 96 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 35 4 96 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 28 4 98 2 23 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1375 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_1544 :
    rowColumnCheck integerGrams directData pair0278 1544 = true :=
  row_decoded_column integerGrams directData pair0278 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1544 4 20 29 36 0 0 0 0 0 pair_query0278.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1544 278 1544 2 1 4 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29
    36 20 102 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 29 20 100 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 36 4 100 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1369 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 29 4 102 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1376 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_1820 :
    rowColumnCheck integerGrams directData pair0278 1820 = true :=
  row_decoded_column integerGrams directData pair0278 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1820 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278
    pair1820 4 20 37 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0278.permutations pair_query1820.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0278 pair1820 278 1820 2 1 4 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1820 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 44 20 5 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 44 37 20 7 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0312 ordered_query2499 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 37 44 4 7 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1377 ordered_query2952 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 37 4 5 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1384 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0278_2026 :
    rowColumnCheck integerGrams directData pair0278 2026 = true :=
  row_decoded_column integerGrams directData pair0278 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair2026 4 20 45 46 0 0 0 0 0 pair_query0278.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair2026 278 2026 2 1 4 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 45
    46 20 39 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 45 20 37 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query3035 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 45 46 4 37 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1385 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 46 45 4 39 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1386 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_2075 :
    rowColumnCheck integerGrams directData pair0278 2075 = true :=
  row_decoded_column integerGrams directData pair0278 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair2075 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278
    pair2075 4 20 47 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0278.permutations pair_query2075.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0278 pair2075 278 2075 2 1 4 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0278 pair_query2075 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 54 20 21 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0315 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 54 47 20 23 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0322 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 47 54 4 23 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1387 ordered_query3622 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 47 4 21 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1394 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0278_2201 :
    rowColumnCheck integerGrams directData pair0278 2201 = true :=
  row_decoded_column integerGrams directData pair0278 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair2201 4 20 55 56 0 0 0 0 0 pair_query0278.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair2201 278 2201 2 1 4 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 55
    56 20 55 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 55 20 53 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 55 56 4 53 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1395 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 56 55 4 55 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1396 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_2230 :
    rowColumnCheck integerGrams directData pair0278 2230 = true :=
  row_decoded_column integerGrams directData pair0278 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair2230 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278
    pair2230 4 20 57 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0278.permutations pair_query2230.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0278 pair2230 278 2230 2 1 4 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0278 pair_query2230 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 64 20 20 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0325 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 64
    57 20 22 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0332 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 57 64 4 22 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1397 ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64
    57 4 20 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1404 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0278_2276 :
    rowColumnCheck integerGrams directData pair0278 2276 = true :=
  row_decoded_column integerGrams directData pair0278 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair2276 4 20 65 66 0 0 0 0 0 pair_query0278.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair2276 278 2276 2 1 4 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 65
    66 20 54 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 65 20 52 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 65 66 4 52 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1405 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 66 65 4 54 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1406 ordered_query4359 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_0022 :
    rowColumnCheck integerGrams directData pair0279 22 = true :=
  row_decoded_column integerGrams directData pair0279 pair0022 22 pair_query0022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair0022 4 21 0 22 0 0 0 0 0 pair_query0279.permutations pair_query0022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair0022 279 22 66 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0022 holo_map066 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    22 21 4 1 10 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0434 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 22 0 21 70 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 0 22 4 70 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1407 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 0 4 4 1 24 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0960 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_0279 :
    rowColumnCheck integerGrams directData pair0279 279 = true :=
  row_decoded_column integerGrams directData pair0279 pair0279 279 pair_query0279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0279 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0279 pair0279 4 21 4 21 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0279.permutations
    pair_query0279.permutations (row_hnum_of_cached_queries integerGrams directData pair0279 pair0279 279 279 66 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0279
    pair_query0279 holo_map066 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 21 21 0 0 4 21 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0289 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 21 4 21 66 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0289 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 21 4 66 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1411 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    21 4 4 0 0 21 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1428 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1411 (by decide +kernel) )) scalar047_03)

theorem coefficient_0279_0520 :
    rowColumnCheck integerGrams directData pair0279 520 = true :=
  row_decoded_column integerGrams directData pair0279 pair0520 520 pair_query0520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0520 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0279 pair0520 4 21 8 20 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0279.permutations
    pair_query0520.permutations (row_hnum_of_cached_queries integerGrams directData pair0279 pair0520 279 520 66 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0279 pair_query0520 holo_map066 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 20 21 64 1 30 34 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1234 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 20 8 21 2 1 4 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0288 ordered_query0557 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 20 4 2 1 15 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1415 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 20 8 4 64 1 24 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1427 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0980 (by decide +kernel) )) scalar030_02)

theorem coefficient_0279_0742 :
    rowColumnCheck integerGrams directData pair0279 742 = true :=
  row_decoded_column integerGrams directData pair0279 pair0742 742 pair_query0742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0742 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair0742 4 21 12 16 0 0 0 0 0 pair_query0279.permutations pair_query0742.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair0742 279 742 66 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0742 holo_map066 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12
    16 21 68 1 20 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 16 12 21 6 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 12 16 4 6 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 12 4 68 1 14 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_0797 :
    rowColumnCheck integerGrams directData pair0279 797 = true :=
  row_decoded_column integerGrams directData pair0279 pair0797 797 pair_query0797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0797 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair0797 4 21 13 17 0 0 0 0 0 pair_query0279.permutations pair_query0797.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair0797 279 797 66 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0797 holo_map066 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13
    17 21 76 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 17 13 21 14 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 17 4 14 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1420 ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 13 4 76 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_0851 :
    rowColumnCheck integerGrams directData pair0279 851 = true :=
  row_decoded_column integerGrams directData pair0279 pair0851 851 pair_query0851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0851 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair0851 4 21 14 18 0 0 0 0 0 pair_query0279.permutations pair_query0851.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair0851 279 851 66 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0851 holo_map066 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14
    18 21 204 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 18 14 21 142 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 18 4 142 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1421 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 14 4 204 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_0904 :
    rowColumnCheck integerGrams directData pair0279 904 = true :=
  row_decoded_column integerGrams directData pair0279 pair0904 904 pair_query0904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair0904 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair0904 4 21 15 19 0 0 0 0 0 pair_query0279.permutations pair_query0904.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair0904 279 904 66 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query0904 holo_map066 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15
    19 21 196 2 20 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0562 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 19 15 21 134 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 19 4 134 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1422 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 15 4 196 2 11 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1426 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_1301 :
    rowColumnCheck integerGrams directData pair0279 1301 = true :=
  row_decoded_column integerGrams directData pair0279 pair1301 1301 pair_query1301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1301 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279
    pair1301 4 21 23 36 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0279.permutations pair_query1301.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0279 pair1301 279 1301 66 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1301 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 36 21 38 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 36 23 21 100 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0304 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23 36 4 100 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1430
    ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 23 4 38 2 22 10 28
    (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1443 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0279_1466 :
    rowColumnCheck integerGrams directData pair0279 1466 = true :=
  row_decoded_column integerGrams directData pair0279 pair1466 1466 pair_query1466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1466 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair1466 4 21 27 35 0 0 0 0 0 pair_query0279.permutations pair_query1466.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair1466 279 1466 66 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1466 holo_map066 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 27 35 21 34 1 4 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0195 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 35 27 21 96 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 35 4 96 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1434 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 27 4 34 1 25 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1442 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1014 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_1504 :
    rowColumnCheck integerGrams directData pair0279 1504 = true :=
  row_decoded_column integerGrams directData pair0279 pair1504 1504 pair_query1504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1504 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair1504 4 21 28 34 0 0 0 0 0 pair_query0279.permutations pair_query1504.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair1504 279 1504 66 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1504 holo_map066 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 28 34 21 98 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 28 21 32 1 4 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 34 4 32 1 35 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 34 28 4 98 2 22 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1441 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_1538 :
    rowColumnCheck integerGrams directData pair0279 1538 = true :=
  row_decoded_column integerGrams directData pair0279 pair1538 1538 pair_query1538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1538 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0279 pair1538 4 21 29 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0279.permutations
    pair_query1538.permutations (row_hnum_of_cached_queries integerGrams directData pair0279 pair1538 279 1538 66 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0279
    pair_query1538 holo_map066 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29 30 21 102 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0297 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 29 21 36 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0298 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 30 4 36 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1436 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30 29 4 102 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
    ordered_query1437 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0279_1979 :
    rowColumnCheck integerGrams directData pair0279 1979 = true :=
  row_decoded_column integerGrams directData pair0279 pair1979 1979 pair_query1979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair1979 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair1979 4 21 43 44 0 0 0 0 0 pair_query0279.permutations pair_query1979.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair1979 279 1979 66 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query1979 holo_map066 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 44 21 69 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 44 43 21 7 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 43 44 4 7 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1450 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 43 4 69 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1451 ordered_query2885 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_2174 :
    rowColumnCheck integerGrams directData pair0279 2174 = true :=
  row_decoded_column integerGrams directData pair0279 pair2174 2174 pair_query2174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair2174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair2174 4 21 53 54 0 0 0 0 0 pair_query0279.permutations pair_query2174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair2174 279 2174 66 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query2174 holo_map066 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    53 54 21 85 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 53 21 23 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 53 54 4 23 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1460 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 53 4 85 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1461 ordered_query3555 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0279_2269 :
    rowColumnCheck integerGrams directData pair0279 2269 = true :=
  row_decoded_column integerGrams directData pair0279 pair2269 2269 pair_query2269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0279 pair2269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0279 pair2269 4 21 63 64 0 0 0 0 0 pair_query0279.permutations pair_query2269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0279 pair2269 279 2269 66 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0279 pair_query2269 holo_map066 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    63 64 21 84 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 63 21 22 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query4242 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 63 64 4 22 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1470 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64 63 4 84 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1471 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_0021 :
    rowColumnCheck integerGrams directData pair0280 21 = true :=
  row_decoded_column integerGrams directData pair0280 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0021 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair0021 4 22 0 21 0 0 0 0 0 pair_query0280.permutations pair_query0021.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair0021 280 21 70 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0021 holo_map070 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    21 22 4 1 10 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0424 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 21 0 22 66 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 0 21 4 66 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1474 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 0 4 4 1 34 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_0280 :
    rowColumnCheck integerGrams directData pair0280 280 = true :=
  row_decoded_column integerGrams directData pair0280 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0280 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0280 pair0280 4 22 4 22 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0280.permutations
    pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData pair0280 pair0280 280 280 70 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0280
    pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 22 22 0 0 4 22 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0290 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 22 4 22 70 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0290 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 22 4 70 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1478 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    22 4 4 0 0 22 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1496 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1478 (by decide +kernel) )) scalar047_03)

theorem coefficient_0280_0516 :
    rowColumnCheck integerGrams directData pair0280 516 = true :=
  row_decoded_column integerGrams directData pair0280 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0516 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair0516 4 22 8 16 0 0 0 0 0 pair_query0280.permutations pair_query0516.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair0516 280 516 70 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0516 holo_map070 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8
    16 22 64 1 30 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1204 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 16 8 22 6 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 16 4 6 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 8 4 64 1 14 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0580 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_0575 :
    rowColumnCheck integerGrams directData pair0280 575 = true :=
  row_decoded_column integerGrams directData pair0280 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0575 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair0575 4 22 9 17 0 0 0 0 0 pair_query0280.permutations pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair0575 280 575 70 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9
    17 22 72 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 17 9 22 14 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 17 4 14 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1483 ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 9 4 72 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_0633 :
    rowColumnCheck integerGrams directData pair0280 633 = true :=
  row_decoded_column integerGrams directData pair0280 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0633 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair0633 4 22 10 18 0 0 0 0 0 pair_query0280.permutations pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair0633 280 633 70 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10
    18 22 200 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 18 10 22 142 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 18 4 142 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1484 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 10 4 200 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_0690 :
    rowColumnCheck integerGrams directData pair0280 690 = true :=
  row_decoded_column integerGrams directData pair0280 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0690 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair0690 4 22 11 19 0 0 0 0 0 pair_query0280.permutations pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair0690 280 690 70 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11
    19 22 192 2 24 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 19 11 22 134 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 19 4 134 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1485 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 11 4 192 2 11 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_0746 :
    rowColumnCheck integerGrams directData pair0280 746 = true :=
  row_decoded_column integerGrams directData pair0280 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair0746 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0280 pair0746 4 22 12 20 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0280.permutations
    pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData pair0280 pair0746 280 746 70 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0280 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 20 22 68 1 20 24 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0824 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 20 12 22 2 1 4 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0288 ordered_query0826 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 20 4 2 1 16 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 20 12 4 68 1 34 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1494 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) )) scalar030_02)

theorem coefficient_0280_1300 :
    rowColumnCheck integerGrams directData pair0280 1300 = true :=
  row_decoded_column integerGrams directData pair0280 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair1300 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0280 pair1300 4 22 23 35 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0280.permutations
    pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData pair0280 pair1300 280 1300 70 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0280
    pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 35 22 38 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0291 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    35 23 22 96 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0303 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23 35 4 96 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1497 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 35 23 4 38 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1509 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0280_1467 :
    rowColumnCheck integerGrams directData pair0280 1467 = true :=
  row_decoded_column integerGrams directData pair0280 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair1467 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair1467 4 22 27 36 0 0 0 0 0 pair_query0280.permutations pair_query1467.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair1467 280 1467 70 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query1467 holo_map070 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 27 36 22 34 1 4 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 36 27 22 100 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 36 4 100 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1501 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36 27 4 34 1 26 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1510 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_1500 :
    rowColumnCheck integerGrams directData pair0280 1500 = true :=
  row_decoded_column integerGrams directData pair0280 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair1500 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280
    pair1500 4 22 28 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0280.permutations pair_query1500.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0280 pair1500 280 1500 70 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0280 pair_query1500 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28 30 22 98 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0296 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 28 22 36 2 1 22 28 1
    (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0298 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 30 4 36 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1502
    ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30 28 4 98 2 21 18 28
    (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0280_1542 :
    rowColumnCheck integerGrams directData pair0280 1542 = true :=
  row_decoded_column integerGrams directData pair0280 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair1542 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair1542 4 22 29 34 0 0 0 0 0 pair_query0280.permutations pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair1542 280 1542 70 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 29 34 22 102 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 29 22 32 1 4 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29 34 4 32 1 36 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 29 4 102 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1508 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_1955 :
    rowColumnCheck integerGrams directData pair0280 1955 = true :=
  row_decoded_column integerGrams directData pair0280 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair1955 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair1955 4 22 42 44 0 0 0 0 0 pair_query0280.permutations pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair1955 280 1955 70 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 44 22 65 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 44 42 22 7 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 42 44 4 7 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1516 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 42 4 65 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1518 ordered_query2818 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_2160 :
    rowColumnCheck integerGrams directData pair0280 2160 = true :=
  row_decoded_column integerGrams directData pair0280 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair2160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair2160 4 22 52 54 0 0 0 0 0 pair_query0280.permutations pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair2160 280 2160 70 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    52 54 22 81 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 52 22 23 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 52 54 4 23 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1526 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 52 4 81 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1528 ordered_query3488 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0280_2265 :
    rowColumnCheck integerGrams directData pair0280 2265 = true :=
  row_decoded_column integerGrams directData pair0280 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0280 pair2265 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0280 pair2265 4 22 62 64 0 0 0 0 0 pair_query0280.permutations pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0280 pair2265 280 2265 70 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0280 pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    62 64 22 80 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 62 22 22 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query4176 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 62 64 4 22 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1536 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 62 4 80 2 5 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1538 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0281_0027 :
    rowColumnCheck integerGrams directData pair0281 27 = true :=
  row_decoded_column integerGrams directData pair0281 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0027 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0281 pair0027 4 23 0 27 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0281.permutations
    pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair0027 281 27 38 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 27 23 4 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    27 0 23 34 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0295 ordered_query0023 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 27 4 34 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1541 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 27 0 4 4 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1568 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) )) scalar030_05)

theorem coefficient_0281_0281 :
    rowColumnCheck integerGrams directData pair0281 281 = true :=
  row_decoded_column integerGrams directData pair0281 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0281 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0281
    pair0281 4 23 4 23 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0281.permutations pair_query0281.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0281 pair0281 281 281 38 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0281 pair_query0281 holo_map038 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 23 23 0 0 4 23 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272
    ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 4 23 38 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0291 ordered_query0291 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 4 23 4 38 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1545 ordered_query1545 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 4 4 0 0 23 4 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1564 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1545 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0281_0344 :
    rowColumnCheck integerGrams directData pair0281 344 = true :=
  row_decoded_column integerGrams directData pair0281 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0344 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0281 pair0344 4 23 5 24 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0281.permutations
    pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair0344 281 344 38 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 24 23 8 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    24 5 23 46 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0292 ordered_query0358 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 5 24 4 46 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1546
    ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 5 4 8 1 5 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0211
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0281_0406 :
    rowColumnCheck integerGrams directData pair0281 406 = true :=
  row_decoded_column integerGrams directData pair0281 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0406 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0281 pair0406 4 23 6 25 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0281.permutations
    pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair0406 281 406 38 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 25 23 136 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0274 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    25 6 23 174 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0293 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 25 4 174 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1547
    ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 6 4 136 1 5 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0211
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0281_0467 :
    rowColumnCheck integerGrams directData pair0281 467 = true :=
  row_decoded_column integerGrams directData pair0281 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0467 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0281 pair0467 4 23 7 26 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0281.permutations
    pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair0467 281 467 38 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 26 23 128 1 1 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0275 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    26 7 23 166 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0294 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 26 4 166 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1548
    ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 7 4 128 1 5 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0211
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0281_0529 :
    rowColumnCheck integerGrams directData pair0281 529 = true :=
  row_decoded_column integerGrams directData pair0281 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0281 pair0529 4 23 8 29 0 0 0 0 0 pair_query0281.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0281 pair0529 281 529 38 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0281 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 29
    23 64 1 30 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 8 23 102 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 8 29 4 102 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1549 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 8 4 64 1 5 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0281_0754 :
    rowColumnCheck integerGrams directData pair0281 754 = true :=
  row_decoded_column integerGrams directData pair0281 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0281 pair0754 4 23 12 28 0 0 0 0 0 pair_query0281.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0281 pair0754 281 754 38 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0281 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 28
    23 68 1 20 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 12 23 98 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 12 28 4 98 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1553 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 12 4 68 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )) scalar065_10)

theorem coefficient_0281_0970 :
    rowColumnCheck integerGrams directData pair0281 970 = true :=
  row_decoded_column integerGrams directData pair0281 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0281 pair0970 4 23 16 34 0 0 0 0 0 pair_query0281.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0281 pair0970 281 970 38 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0281 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 34 23 6 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0284 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 16 23 32 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1095 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 34 4 32 1 20 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1557 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 34 16 4 6 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1575 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0281_1160 :
    rowColumnCheck integerGrams directData pair0281 1160 = true :=
  row_decoded_column integerGrams directData pair0281 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0281 pair1160 4 23 20 30 0 0 0 0 0 pair_query0281.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0281 pair1160 281 1160 38 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0281 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 30 23 2 1 4 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 20 23 36 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query1363 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20 30 4 36 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1561 ordered_query2014
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 20 4 2 1 20 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1571 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )) scalar065_10)

theorem coefficient_0281_1212 :
    rowColumnCheck integerGrams directData pair0281 1212 = true :=
  row_decoded_column integerGrams directData pair0281 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1212 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0281
    pair1212 4 23 21 36 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0281.permutations pair_query1212.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0281 pair1212 281 1212 38 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0281 pair_query1212 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 36 23 66 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0289 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 36 21 23 100 2 8 25 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0304 ordered_query1430 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21 36 4 100 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1562
    ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 36 21 4 66 2 20 18 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1577 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0281_1256 :
    rowColumnCheck integerGrams directData pair0281 1256 = true :=
  row_decoded_column integerGrams directData pair0281 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1256 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0281 pair1256 4 23 22 35 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0281.permutations
    pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair1256 281 1256 38 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 35 23 70 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0290 ordered_query2368 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    35 22 23 96 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0303 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 35 4 96 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1563 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 35 22 4 70 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1576 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0281_1931 :
    rowColumnCheck integerGrams directData pair0281 1931 = true :=
  row_decoded_column integerGrams directData pair0281 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1931 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0281 pair1931 4 23 41 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0281.permutations
    pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair1931 281 1931 38 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 45 23 1 1 4 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0309 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 45 41 23 39 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0313 ordered_query2770 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 41 45 4 39 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1582 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    45 41 4 1 1 8 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1586 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0334 (by decide +kernel) )) scalar063_03)

theorem coefficient_0281_2146 :
    rowColumnCheck integerGrams directData pair0281 2146 = true :=
  row_decoded_column integerGrams directData pair0281 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair2146 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0281 pair2146 4 23 51 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0281.permutations
    pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair2146 281 2146 38 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 55 23 17 1 4 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0319 ordered_query3708 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 55 51 23 55 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0323 ordered_query3440 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 51 55 4 55 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1592 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    55 51 4 17 1 8 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0334 (by decide +kernel) )) scalar063_03)

theorem coefficient_0281_2261 :
    rowColumnCheck integerGrams directData pair0281 2261 = true :=
  row_decoded_column integerGrams directData pair0281 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair2261 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0281 pair2261 4 23 61 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0281.permutations
    pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData pair0281 pair2261 281 2261 38 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0281
    pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 65 23 16 1 4 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0329 ordered_query4378 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 65 61 23 54 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0333 ordered_query4110 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 61 65 4 54 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1602 ordered_query4359 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 65 61 4 16 1 8 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1606 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0334 (by decide +kernel) )) scalar063_03)

theorem coefficient_0282_0093 :
    rowColumnCheck integerGrams directData pair0282 93 = true :=
  row_decoded_column integerGrams directData pair0282 pair0093 93 pair_query0093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0093 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282
    pair0093 4 24 1 27 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0282.permutations pair_query0093.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0282 pair0093 282 93 46 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0093 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 27 24 12 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 1 24 34 1 4 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0295 ordered_query0091 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 27 4 34 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1609
    ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 1 4 12 2 3 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0282_0282 :
    rowColumnCheck integerGrams directData pair0282 282 = true :=
  row_decoded_column integerGrams directData pair0282 pair0282 282 pair_query0282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0282 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0282 pair0282 4 24 4 24 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0282.permutations
    pair_query0282.permutations (row_hnum_of_cached_queries integerGrams directData pair0282 pair0282 282 282 46 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0282
    pair_query0282 holo_map046 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 24 24 0 0 4 24 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0292 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 24 4 24 46 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0292 ordered_query0292 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 4 24 4 46 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1612 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    24 4 4 0 0 24 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1632 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1612 (by decide +kernel) )) scalar030_06)

theorem coefficient_0282_0343 :
    rowColumnCheck integerGrams directData pair0282 343 = true :=
  row_decoded_column integerGrams directData pair0282 pair0343 343 pair_query0343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0343 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282
    pair0343 4 24 5 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0282.permutations pair_query0343.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0282 pair0343 282 343 46 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0343 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 23 24 8 1 1 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0273
    ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 5 24 38 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0291 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 24 5 23 4 38 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1613 ordered_query1545 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 5 4 8 1 15 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1631 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0611 (by decide +kernel) )) scalar030_03)

theorem coefficient_0282_0407 :
    rowColumnCheck integerGrams directData pair0282 407 = true :=
  row_decoded_column integerGrams directData pair0282 pair0407 407 pair_query0407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0407 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282 pair0407 4 24 6 26 0 0 0 0 0 pair_query0282.permutations pair_query0407.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0282 pair0407 282 407 46 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0407 holo_map046 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 26
    24 136 1 1 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 26 6 24 166 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 26 4 166 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1614 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 6 4 136 1 25 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1011 (by decide +kernel) )) scalar065_10)

theorem coefficient_0282_0466 :
    rowColumnCheck integerGrams directData pair0282 466 = true :=
  row_decoded_column integerGrams directData pair0282 pair0466 466 pair_query0466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0466 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282 pair0466 4 24 7 25 0 0 0 0 0 pair_query0282.permutations pair_query0466.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0282 pair0466 282 466 46 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0466 holo_map046 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 25
    24 128 1 1 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0065 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 25 7 24 174 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 25 4 174 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1615 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 7 4 128 1 35 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0282_0587 :
    rowColumnCheck integerGrams directData pair0282 587 = true :=
  row_decoded_column integerGrams directData pair0282 pair0587 587 pair_query0587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0587 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282 pair0587 4 24 9 29 0 0 0 0 0 pair_query0282.permutations pair_query0587.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0282 pair0587 282 587 46 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0587 holo_map046 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 29
    24 72 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 9 24 102 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query0627 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 9 29 4 102 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1617 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 9 4 72 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )) scalar065_10)

theorem coefficient_0282_0808 :
    rowColumnCheck integerGrams directData pair0282 808 = true :=
  row_decoded_column integerGrams directData pair0282 pair0808 808 pair_query0808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0808 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282 pair0808 4 24 13 28 0 0 0 0 0 pair_query0282.permutations pair_query0808.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0282 pair0808 282 808 46 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0808 holo_map046 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 28
    24 76 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 13 24 98 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 28 4 98 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1621 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 13 4 76 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0282_1020 :
    rowColumnCheck integerGrams directData pair0282 1020 = true :=
  row_decoded_column integerGrams directData pair0282 pair1020 1020 pair_query1020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair1020 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282 pair1020 4 24 17 34 0 0 0 0 0 pair_query0282.permutations pair_query1020.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0282 pair1020 282 1020 46 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0282 pair_query1020 holo_map046 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 17
    34 24 14 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 34 17 24 32 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 34 4 32 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1625 ordered_query2282 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 34 17 4 14 3 14 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1642
    ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0282_1161 :
    rowColumnCheck integerGrams directData pair0282 1161 = true :=
  row_decoded_column integerGrams directData pair0282 pair1161 1161 pair_query1161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair1161 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0282 pair1161 4 24 20 31 0 0 0 0 0 pair_query0282.permutations pair_query1161.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0282 pair1161 282 1161 46 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0282 pair_query1161 holo_map046 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    31 24 2 1 4 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 20 24 44 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query1364 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 31 4 44 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1628 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 20 4 2 1 21 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1639 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )) scalar065_10)

theorem coefficient_0283_0158 :
    rowColumnCheck integerGrams directData pair0283 158 = true :=
  row_decoded_column integerGrams directData pair0283 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0158 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283
    pair0158 4 25 2 27 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0283.permutations pair_query0158.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0283 pair0158 283 158 174 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0158 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 27 25 140 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 2 25 34 1 4 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0295 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 27 4 34 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1677
    ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 2 4 140 2 3 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0283_0283 :
    rowColumnCheck integerGrams directData pair0283 283 = true :=
  row_decoded_column integerGrams directData pair0283 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0283 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0283 pair0283 4 25 4 25 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0283.permutations
    pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData pair0283 pair0283 283 283 174 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0283
    pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 25 25 0 0 4 25 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0293 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 25 4 25 174 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0293 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 25 4 174 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1679 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    25 4 4 0 0 25 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1700 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1679 (by decide +kernel) )) scalar030_06)

theorem coefficient_0283_0346 :
    rowColumnCheck integerGrams directData pair0283 346 = true :=
  row_decoded_column integerGrams directData pair0283 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0346 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283 pair0346 4 25 5 26 0 0 0 0 0 pair_query0283.permutations pair_query0346.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0283 pair0346 283 346 174 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0346 holo_map174 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    26 25 8 1 1 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0075 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 26 5 25 166 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 26 4 166 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1680 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 5 4 8 1 25 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1011 (by decide +kernel) )) scalar065_10)

theorem coefficient_0283_0404 :
    rowColumnCheck integerGrams directData pair0283 404 = true :=
  row_decoded_column integerGrams directData pair0283 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0404 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283
    pair0404 4 25 6 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0283.permutations pair_query0404.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0283 pair0404 283 404 174 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0404 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 23 25 136 1 1 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0274 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 6 25 38 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0291 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 6 23 4 38 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1681 ordered_query1545 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 6 4 136 1 15 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1698 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0611 (by decide +kernel) )) scalar030_03)

theorem coefficient_0283_0465 :
    rowColumnCheck integerGrams directData pair0283 465 = true :=
  row_decoded_column integerGrams directData pair0283 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283 pair0465 4 25 7 24 0 0 0 0 0 pair_query0283.permutations pair_query0465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0283 pair0465 283 465 174 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0465 holo_map174 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7
    24 25 128 1 1 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 24 7 25 46 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 24 4 46 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1682 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 7 4 128 1 25 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1011 (by decide +kernel) )) scalar065_10)

theorem coefficient_0283_0644 :
    rowColumnCheck integerGrams directData pair0283 644 = true :=
  row_decoded_column integerGrams directData pair0283 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0644 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283 pair0644 4 25 10 29 0 0 0 0 0 pair_query0283.permutations pair_query0644.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0283 pair0644 283 644 174 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0644 holo_map174 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 29
    25 200 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 29 10 25 102 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 10 29 4 102 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1685 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 10 4 200 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0674 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )) scalar065_10)

theorem coefficient_0283_0861 :
    rowColumnCheck integerGrams directData pair0283 861 = true :=
  row_decoded_column integerGrams directData pair0283 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0861 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283 pair0861 4 25 14 28 0 0 0 0 0 pair_query0283.permutations pair_query0861.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0283 pair0861 283 861 174 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0861 holo_map174 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 28
    25 204 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 14 25 98 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 28 4 98 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1689 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 14 4 204 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0942 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0283_1069 :
    rowColumnCheck integerGrams directData pair0283 1069 = true :=
  row_decoded_column integerGrams directData pair0283 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair1069 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283 pair1069 4 25 18 34 0 0 0 0 0 pair_query0283.permutations pair_query1069.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0283 pair1069 283 1069 174 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0283 pair_query1069 holo_map174 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 34 25 142 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 18 25 32 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 34 4 32 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1693 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 18 4 142 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1709 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0283_1162 :
    rowColumnCheck integerGrams directData pair0283 1162 = true :=
  row_decoded_column integerGrams directData pair0283 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair1162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0283 pair1162 4 25 20 32 0 0 0 0 0 pair_query0283.permutations pair_query1162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0283 pair1162 283 1162 174 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0283 pair_query1162 holo_map174 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 32 25 2 1 4 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 20 25 172 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 32 4 172 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1695 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 20 4 2 1 22 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1707 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )) scalar065_10)

theorem coefficient_0284_0222 :
    rowColumnCheck integerGrams directData pair0284 222 = true :=
  row_decoded_column integerGrams directData pair0284 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0222 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0284
    pair0222 4 26 3 27 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0284.permutations pair_query0222.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0284 pair0222 284 222 166 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0222 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 27 26 132 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 3 26 34 1 4 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0295 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 27 4 34 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1745
    ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 3 4 132 2 3 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085
    (by decide +kernel) )) scalar030_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
