/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch004.coefficient_0214_0278
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0214_0278 :
    rowColumnCheck integerGrams directData pair0214 278 = true :=
  row_decoded_column integerGrams directData pair0214 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0278 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214
    pair0278 3 19 4 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0214.permutations pair_query0278.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0214 pair0278 214 278 2 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0214 pair_query0278 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 20 19 132 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 20 4 19 134 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0221 ordered_query0287 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 4 20 3 134 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1277 ordered_query1343 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 4 3 132 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0214_0521 :
    rowColumnCheck integerGrams directData pair0214 521 = true :=
  row_decoded_column integerGrams directData pair0214 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0521 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214
    pair0521 3 19 8 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0214.permutations pair_query0521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0214 pair0521 214 521 2 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0214 pair_query0521 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 21 19 196 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 21 8 19 198 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0222 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 8 21 3 198 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1281 ordered_query1410 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 8 3 196 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0214_0748 :
    rowColumnCheck integerGrams directData pair0214 748 = true :=
  row_decoded_column integerGrams directData pair0214 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair0748 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214
    pair0748 3 19 12 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0214.permutations pair_query0748.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0214 pair0748 214 748 2 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0214 pair_query0748 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 22 19 192 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 22 12 19 194 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0223 ordered_query0823 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 12 22 3 194 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1285 ordered_query1477 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 12 3 192 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0214_1295 :
    rowColumnCheck integerGrams directData pair0214 1295 = true :=
  row_decoded_column integerGrams directData pair0214 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1295 3 19 23 30 0 0 0 0 0 pair_query0214.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1295 214 1295 2 1 3 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23
    30 19 162 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query2029 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 30 23 19 160 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1560 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 23 30 3 160 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1296 ordered_query2013
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 30 23 3 162 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1303 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1339 :
    rowColumnCheck integerGrams directData pair0214 1339 = true :=
  row_decoded_column integerGrams directData pair0214 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1339 3 19 24 31 0 0 0 0 0 pair_query0214.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1339 214 1339 2 1 3 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24
    31 19 170 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 31 24 19 168 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query1627 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 24 31 3 168 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1297 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 31 24 3 170 2 23 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1304 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1382 :
    rowColumnCheck integerGrams directData pair0214 1382 = true :=
  row_decoded_column integerGrams directData pair0214 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1382 3 19 25 32 0 0 0 0 0 pair_query0214.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1382 214 1382 2 1 3 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 25
    32 19 42 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 25 19 40 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 25 32 3 40 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1298 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 32 25 3 42 2 23 18 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1305 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1424 :
    rowColumnCheck integerGrams directData pair0214 1424 = true :=
  row_decoded_column integerGrams directData pair0214 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1424 3 19 26 33 0 0 0 0 0 pair_query0214.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1424 214 1424 2 1 3 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    33 19 34 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2230 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 26 19 32 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 33 3 32 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1299 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 33 26 3 34 1 23 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1306 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1465 :
    rowColumnCheck integerGrams directData pair0214 1465 = true :=
  row_decoded_column integerGrams directData pair0214 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1465 3 19 27 34 0 0 0 0 0 pair_query0214.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1465 214 1465 2 1 3 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 27
    34 19 166 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 27 19 164 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27 34 3 164 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1300 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 34 27 3 166 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1307 ordered_query1812
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1505 :
    rowColumnCheck integerGrams directData pair0214 1505 = true :=
  row_decoded_column integerGrams directData pair0214 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1505 3 19 28 35 0 0 0 0 0 pair_query0214.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1505 214 1505 2 1 3 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 28
    35 19 230 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 28 19 228 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 35 3 228 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1301 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 28 3 230 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1308 ordered_query1879
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1544 :
    rowColumnCheck integerGrams directData pair0214 1544 = true :=
  row_decoded_column integerGrams directData pair0214 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair1544 3 19 29 36 0 0 0 0 0 pair_query0214.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair1544 214 1544 2 1 3 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 29
    36 19 226 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query2431 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 29 19 224 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29 36 3 224 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1302 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 36 29 3 226 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1309 ordered_query1946
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_1820 :
    rowColumnCheck integerGrams directData pair0214 1820 = true :=
  row_decoded_column integerGrams directData pair0214 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair1820 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214
    pair1820 3 19 37 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0214.permutations pair_query1820.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0214 pair1820 214 1820 2 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0214 pair_query1820 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 44 19 129 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query2967 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 44 37 19 131 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0245 ordered_query2498 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 37 44 3 131 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1310 ordered_query2951 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 44 37 3 129 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1317 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0214_2026 :
    rowColumnCheck integerGrams directData pair0214 2026 = true :=
  row_decoded_column integerGrams directData pair0214 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair2026 3 19 45 46 0 0 0 0 0 pair_query0214.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair2026 214 2026 2 1 3 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 45
    46 19 163 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query3101 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 45 19 161 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query3034 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 45 46 3 161 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1318 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 46 45 3 163 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1319 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_2075 :
    rowColumnCheck integerGrams directData pair0214 2075 = true :=
  row_decoded_column integerGrams directData pair0214 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2075 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214
    pair2075 3 19 47 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0214.permutations pair_query2075.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0214 pair2075 214 2075 2 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2075 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 54 19 145 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3637 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 54 47 19 147 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0255 ordered_query3168 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 47 54 3 147 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1320 ordered_query3621 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 54 47 3 145 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1327 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0214_2201 :
    rowColumnCheck integerGrams directData pair0214 2201 = true :=
  row_decoded_column integerGrams directData pair0214 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair2201 3 19 55 56 0 0 0 0 0 pair_query0214.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair2201 214 2201 2 1 3 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 55
    56 19 179 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query3771 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 55 19 177 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query3704 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 55 56 3 177 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1328 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 56 55 3 179 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1329 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0214_2230 :
    rowColumnCheck integerGrams directData pair0214 2230 = true :=
  row_decoded_column integerGrams directData pair0214 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2230 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214
    pair2230 3 19 57 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0214.permutations pair_query2230.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0214 pair2230 214 2230 2 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2230 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 64 19 144 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0258 ordered_query4307 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 64
    57 19 146 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0265 ordered_query3838 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 57 64 3 146 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1330 ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 64
    57 3 144 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1337 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0214_2276 :
    rowColumnCheck integerGrams directData pair0214 2276 = true :=
  row_decoded_column integerGrams directData pair0214 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0214 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0214 pair2276 3 19 65 66 0 0 0 0 0 pair_query0214.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0214 pair2276 214 2276 2 1 3 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0214 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 65
    66 19 178 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query4441 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 65 19 176 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query4374 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 65 66 3 176 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1338 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 66 65 3 178 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1339 ordered_query4358 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0215_0215 :
    rowColumnCheck integerGrams directData pair0215 215 = true :=
  row_decoded_column integerGrams directData pair0215 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0215 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0215 pair0215 3 20 3 20 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0215.permutations
    pair_query0215.permutations (row_hnum_of_cached_queries integerGrams directData pair0215 pair0215 215 215 134 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0215
    pair_query0215 holo_map134 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 20 20 0 0 3 20 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0221 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 20 3 20 134 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0221 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 3 20 3 134 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1343 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    20 3 3 0 0 20 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1360 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1343 (by decide +kernel) )) scalar030_06)

theorem coefficient_0215_0277 :
    rowColumnCheck integerGrams directData pair0215 277 = true :=
  row_decoded_column integerGrams directData pair0215 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0277 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215
    pair0277 3 20 4 19 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0215.permutations pair_query0277.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0215 pair0277 215 277 134 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0277 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 19 20 132 2 1 2 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 4 20 2 1 3 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0220 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 19 3 2 1 14 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1344
    ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 4 3 132 2 11 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0215_0338 :
    rowColumnCheck integerGrams directData pair0215 338 = true :=
  row_decoded_column integerGrams directData pair0215 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0338 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215 pair0338 3 20 5 18 0 0 0 0 0 pair_query0215.permutations pair_query0338.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0215 pair0338 215 338 134 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0338 holo_map134 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    18 20 140 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 18 5 20 10 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 18 3 10 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1345 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 5 3 140 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) )) scalar065_10)

theorem coefficient_0215_0398 :
    rowColumnCheck integerGrams directData pair0215 398 = true :=
  row_decoded_column integerGrams directData pair0215 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0398 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215 pair0398 3 20 6 17 0 0 0 0 0 pair_query0215.permutations pair_query0398.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0215 pair0398 215 398 134 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0398 holo_map134 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    17 20 12 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 17 6 20 138 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 17 3 138 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1346 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 6 3 12 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) )) scalar065_10)

theorem coefficient_0215_0457 :
    rowColumnCheck integerGrams directData pair0215 457 = true :=
  row_decoded_column integerGrams directData pair0215 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0457 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215
    pair0457 3 20 7 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0215.permutations pair_query0457.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0215 pair0457 215 457 134 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0457 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 16 20 4 1 3 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0208
    ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 7 20 130 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0217 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 7 16 3 130 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1347 ordered_query1075 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 7 3 4 1 14 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1356 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) )) scalar030_03)

theorem coefficient_0215_0693 :
    rowColumnCheck integerGrams directData pair0215 693 = true :=
  row_decoded_column integerGrams directData pair0215 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0693 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215 pair0693 3 20 11 22 0 0 0 0 0 pair_query0215.permutations pair_query0693.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0215 pair0693 215 693 134 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0693 holo_map134 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 22
    20 68 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 22 11 20 194 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 22 3 194 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1351 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 11 3 68 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0215_0906 :
    rowColumnCheck integerGrams directData pair0215 906 = true :=
  row_decoded_column integerGrams directData pair0215 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair0906 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215 pair0906 3 20 15 21 0 0 0 0 0 pair_query0215.permutations pair_query0906.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0215 pair0906 215 906 134 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0215 pair_query0906 holo_map134 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 21
    20 64 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 21 15 20 198 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 21 3 198 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1355 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 15 3 64 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0215_1425 :
    rowColumnCheck integerGrams directData pair0215 1425 = true :=
  row_decoded_column integerGrams directData pair0215 pair1425 1425 pair_query1425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair1425 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215 pair1425 3 20 26 34 0 0 0 0 0 pair_query0215.permutations pair_query1425.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0215 pair1425 215 1425 134 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0215 pair_query1425 holo_map134 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    34 20 34 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 26 20 164 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 34 3 164 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1366 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 26 3 34 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0215_1464 :
    rowColumnCheck integerGrams directData pair0215 1464 = true :=
  row_decoded_column integerGrams directData pair0215 pair1464 1464 pair_query1464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0215 pair1464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0215 pair1464 3 20 27 33 0 0 0 0 0 pair_query0215.permutations pair_query1464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0215 pair1464 215 1464 134 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0215 pair_query1464 holo_map134 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 27
    33 20 166 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 27 20 32 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 33 3 32 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33 27 3 166 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1373 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0216_0216 :
    rowColumnCheck integerGrams directData pair0216 216 = true :=
  row_decoded_column integerGrams directData pair0216 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0216 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0216 pair0216 3 21 3 21 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0216.permutations
    pair_query0216.permutations (row_hnum_of_cached_queries integerGrams directData pair0216 pair0216 216 216 198 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0216
    pair_query0216 holo_map198 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 21 21 0 0 3 21 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0222 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 21 3 21 198 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0222 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 3 21 3 198 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1410 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    21 3 3 0 0 21 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1428 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1410 (by decide +kernel) )) scalar030_06)

theorem coefficient_0216_0463 :
    rowColumnCheck integerGrams directData pair0216 463 = true :=
  row_decoded_column integerGrams directData pair0216 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0463 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216 pair0463 3 21 7 22 0 0 0 0 0 pair_query0216.permutations pair_query0463.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0216 pair0463 216 463 198 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0463 holo_map198 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    22 21 4 1 3 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 22 7 21 194 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query0490 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 22 3 194 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1414 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 7 3 4 1 24 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0216_0519 :
    rowColumnCheck integerGrams directData pair0216 519 = true :=
  row_decoded_column integerGrams directData pair0216 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0519 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216
    pair0519 3 21 8 19 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0216.permutations pair_query0519.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0216 pair0519 216 519 198 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0519 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 19 21 196 2 1 2 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 8 21 2 1 3 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0220 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 19 3 2 1 15 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1415
    ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 8 3 196 2 11 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0216_0576 :
    rowColumnCheck integerGrams directData pair0216 576 = true :=
  row_decoded_column integerGrams directData pair0216 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0576 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216 pair0576 3 21 9 18 0 0 0 0 0 pair_query0216.permutations pair_query0576.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0216 pair0576 216 576 198 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0576 holo_map198 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9
    18 21 204 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 18 9 21 10 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 18 3 10 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1416 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 9 3 204 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) )) scalar065_10)

theorem coefficient_0216_0632 :
    rowColumnCheck integerGrams directData pair0216 632 = true :=
  row_decoded_column integerGrams directData pair0216 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0632 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216 pair0632 3 21 10 17 0 0 0 0 0 pair_query0216.permutations pair_query0632.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0216 pair0632 216 632 198 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0632 holo_map198 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    17 21 76 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 17 10 21 138 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 17 3 138 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1417 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 10 3 76 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) )) scalar065_10)

theorem coefficient_0216_0687 :
    rowColumnCheck integerGrams directData pair0216 687 = true :=
  row_decoded_column integerGrams directData pair0216 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0687 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216
    pair0687 3 21 11 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0216.permutations pair_query0687.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0216 pair0687 216 687 198 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0687 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 16 21 68 1 3 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0212 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 11 21 130 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0217 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 11 16 3 130 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1418 ordered_query1075 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 11 3 68 1 14 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1423 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) )) scalar030_03)

theorem coefficient_0216_0905 :
    rowColumnCheck integerGrams directData pair0216 905 = true :=
  row_decoded_column integerGrams directData pair0216 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair0905 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216 pair0905 3 21 15 20 0 0 0 0 0 pair_query0216.permutations pair_query0905.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0216 pair0905 216 905 198 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0216 pair_query0905 holo_map198 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15
    20 21 64 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 20 15 21 134 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 20 3 134 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1422 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 15 3 64 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0216_1426 :
    rowColumnCheck integerGrams directData pair0216 1426 = true :=
  row_decoded_column integerGrams directData pair0216 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair1426 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216 pair1426 3 21 26 35 0 0 0 0 0 pair_query0216.permutations pair_query1426.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0216 pair1426 216 1426 198 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0216 pair_query1426 holo_map198 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    35 21 34 1 3 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 26 21 228 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 35 3 228 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1433 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 26 3 34 1 25 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0216_1503 :
    rowColumnCheck integerGrams directData pair0216 1503 = true :=
  row_decoded_column integerGrams directData pair0216 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0216 pair1503 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0216 pair1503 3 21 28 33 0 0 0 0 0 pair_query0216.permutations pair_query1503.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0216 pair1503 216 1503 198 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0216 pair_query1503 holo_map198 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 28
    33 21 230 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 28 21 32 1 3 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 33 3 32 1 35 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 28 3 230 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1440 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0217_0217 :
    rowColumnCheck integerGrams directData pair0217 217 = true :=
  row_decoded_column integerGrams directData pair0217 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0217 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0217 pair0217 3 22 3 22 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0217.permutations
    pair_query0217.permutations (row_hnum_of_cached_queries integerGrams directData pair0217 pair0217 217 217 194 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0217
    pair_query0217 holo_map194 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 22 22 0 0 3 22 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0223 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 22 3 22 194 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0223 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 3 22 3 194 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1477 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    22 3 3 0 0 22 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1496 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1477 (by decide +kernel) )) scalar030_06)

theorem coefficient_0217_0462 :
    rowColumnCheck integerGrams directData pair0217 462 = true :=
  row_decoded_column integerGrams directData pair0217 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0462 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217 pair0462 3 22 7 21 0 0 0 0 0 pair_query0217.permutations pair_query0462.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0217 pair0462 217 462 194 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0217 pair_query0462 holo_map194 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    21 22 4 1 3 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 21 7 22 198 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 21 3 198 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1481 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 7 3 4 1 34 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0217_0691 :
    rowColumnCheck integerGrams directData pair0217 691 = true :=
  row_decoded_column integerGrams directData pair0217 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0691 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217 pair0691 3 22 11 20 0 0 0 0 0 pair_query0217.permutations pair_query0691.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0217 pair0691 217 691 194 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0217 pair_query0691 holo_map194 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    20 22 68 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 20 11 22 134 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 20 3 134 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1485 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 11 3 68 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0217_0745 :
    rowColumnCheck integerGrams directData pair0217 745 = true :=
  row_decoded_column integerGrams directData pair0217 pair0745 745 pair_query0745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0745 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217
    pair0745 3 22 12 19 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0217.permutations pair_query0745.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0217 pair0745 217 745 194 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0217 pair_query0745 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 19 22 192 2 1 2 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 12 22 2 1 3 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0220 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 19 3 2 1 16 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1486
    ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 12 3 192 2 11 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0217_0798 :
    rowColumnCheck integerGrams directData pair0217 798 = true :=
  row_decoded_column integerGrams directData pair0217 pair0798 798 pair_query0798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0798 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217 pair0798 3 22 13 18 0 0 0 0 0 pair_query0217.permutations pair_query0798.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0217 pair0798 217 798 194 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0217 pair_query0798 holo_map194 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13
    18 22 200 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 18 13 22 10 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 18 3 10 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1487 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 13 3 200 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0874
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) )) scalar065_10)

theorem coefficient_0217_0850 :
    rowColumnCheck integerGrams directData pair0217 850 = true :=
  row_decoded_column integerGrams directData pair0217 pair0850 850 pair_query0850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0850 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217 pair0850 3 22 14 17 0 0 0 0 0 pair_query0217.permutations pair_query0850.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0217 pair0850 217 850 194 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0217 pair_query0850 holo_map194 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14
    17 22 72 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 17 14 22 138 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 17 3 138 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1488 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 14 3 72 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) )) scalar065_10)

theorem coefficient_0217_0901 :
    rowColumnCheck integerGrams directData pair0217 901 = true :=
  row_decoded_column integerGrams directData pair0217 pair0901 901 pair_query0901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair0901 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217
    pair0901 3 22 15 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0217.permutations pair_query0901.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0217 pair0901 217 901 194 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0217 pair_query0901 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 16 22 64 1 3 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0216 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 15 22 130 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0217 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 15 16 3 130 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1489 ordered_query1075 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 15 3 64 1 14 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1490 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) )) scalar030_03)

theorem coefficient_0217_1427 :
    rowColumnCheck integerGrams directData pair0217 1427 = true :=
  row_decoded_column integerGrams directData pair0217 pair1427 1427 pair_query1427.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair1427 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217 pair1427 3 22 26 36 0 0 0 0 0 pair_query0217.permutations pair_query1427.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0217 pair1427 217 1427 194 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0217 pair_query1427 holo_map194 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    36 22 34 1 3 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 26 22 224 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26 36 3 224 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1500 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36 26 3 34 1 26 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0217_1541 :
    rowColumnCheck integerGrams directData pair0217 1541 = true :=
  row_decoded_column integerGrams directData pair0217 pair1541 1541 pair_query1541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0217 pair1541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0217 pair1541 3 22 29 33 0 0 0 0 0 pair_query0217.permutations pair_query1541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0217 pair1541 217 1541 194 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0217 pair_query1541 holo_map194 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 29
    33 22 226 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 29 22 32 1 3 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29 33 3 32 1 36 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 33 29 3 226 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1507 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0218_0026 :
    rowColumnCheck integerGrams directData pair0218 26 = true :=
  row_decoded_column integerGrams directData pair0218 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0026 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0218 pair0026 3 23 0 26 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0218.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair0026 218 26 162 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 26 23 128 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    26 0 23 34 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0227 ordered_query0023 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 26 3 34 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1541 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 26 0 3 128 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1567 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) )) scalar030_05)

theorem coefficient_0218_0091 :
    rowColumnCheck integerGrams directData pair0218 91 = true :=
  row_decoded_column integerGrams directData pair0218 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0218 pair0091 3 23 1 25 0 0 0 0 0 pair_query0218.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0218 pair0091 218 91 162 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0218 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    25 23 136 1 30 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 1 23 42 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query0090 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 1 25 3 42 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1542 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 1 3 136 1 5 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0218_0155 :
    rowColumnCheck integerGrams directData pair0218 155 = true :=
  row_decoded_column integerGrams directData pair0218 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0218 pair0155 3 23 2 24 0 0 0 0 0 pair_query0218.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0218 pair0155 218 155 162 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0218 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    24 23 8 1 30 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 24 2 23 170 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query0157 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 2 24 3 170 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1543 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 2 3 8 1 5 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0218_0218 :
    rowColumnCheck integerGrams directData pair0218 218 = true :=
  row_decoded_column integerGrams directData pair0218 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0218 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0218
    pair0218 3 23 3 23 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0218.permutations pair_query0218.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0218 pair0218 218 218 162 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0218 pair_query0218 holo_map162 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 23 23 0 0 3 23 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 3 23 162 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0224 ordered_query0224 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 3 23 3 162 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1544 ordered_query1544
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 3 3 0 0 23 3 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1564 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1544 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0218_0468 :
    rowColumnCheck integerGrams directData pair0218 468 = true :=
  row_decoded_column integerGrams directData pair0218 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0468 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0218 pair0468 3 23 7 27 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0218.permutations
    pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair0468 218 468 162 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 27 23 4 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0208 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    27 7 23 166 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0228 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 27 3 166 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1548
    ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 7 3 4 1 5 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0213
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0218_0699 :
    rowColumnCheck integerGrams directData pair0218 699 = true :=
  row_decoded_column integerGrams directData pair0218 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0699 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0218 pair0699 3 23 11 28 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0218.permutations
    pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair0699 218 699 162 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 28 23 68 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0212 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    28 11 23 230 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0229 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 28 3 230 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1552
    ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 11 3 68 1 5 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0213
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0218_0914 :
    rowColumnCheck integerGrams directData pair0218 914 = true :=
  row_decoded_column integerGrams directData pair0218 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0914 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0218 pair0914 3 23 15 29 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0218.permutations
    pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair0914 218 914 162 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 29 23 64 1 3 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0216 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    29 15 23 226 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0230 ordered_query1028 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 15 29 3 226 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1556
    ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 15 3 64 1 5 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1570 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0213
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0218_0969 :
    rowColumnCheck integerGrams directData pair0218 969 = true :=
  row_decoded_column integerGrams directData pair0218 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0218 pair0969 3 23 16 33 0 0 0 0 0 pair_query0218.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0218 pair0969 218 969 162 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0218 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    16 33 23 130 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 16 23 32 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1095 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 33 3 32 1 20 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1557 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 33 16 3 130 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1574 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0218_1018 :
    rowColumnCheck integerGrams directData pair0218 1018 = true :=
  row_decoded_column integerGrams directData pair0218 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair1018 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0218
    pair1018 3 23 17 32 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0218.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0218 pair1018 218 1018 162 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0218 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17 32 23 138 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0218 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 32 17 23 40 2 9 25 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0233 ordered_query1162 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 17 32 3 40 2 20 18 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1558
    ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 32 17 3 138 2 20 18
    28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1573 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0218_1066 :
    rowColumnCheck integerGrams directData pair0218 1066 = true :=
  row_decoded_column integerGrams directData pair0218 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair1066 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0218 pair1066 3 23 18 31 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0218.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair1066 218 1066 162 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 18 31 23 10 2 9 25 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0219 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    31 18 23 168 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0232 ordered_query1229 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 18 31 3 168 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1559 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 31 18 3 10 2 20 18 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1572 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0218_1113 :
    rowColumnCheck integerGrams directData pair0218 1113 = true :=
  row_decoded_column integerGrams directData pair0218 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0218 pair1113 3 23 19 30 0 0 0 0 0 pair_query0218.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0218 pair1113 218 1113 162 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0218 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 30 23 2 1 3 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 30 19 23 160 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19 30 3 160 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1560 ordered_query2013
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 19 3 2 1 20 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1571 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )) scalar065_10)

theorem coefficient_0218_1905 :
    rowColumnCheck integerGrams directData pair0218 1905 = true :=
  row_decoded_column integerGrams directData pair0218 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair1905 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0218 pair1905 3 23 40 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0218.permutations
    pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair1905 218 1905 162 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 45 23 1 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0241 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 45 40 23 163 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0246 ordered_query2703 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 40 45 3 163 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1581 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    45 40 3 1 1 8 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1586 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0333 (by decide +kernel) )) scalar063_03)

theorem coefficient_0218_2130 :
    rowColumnCheck integerGrams directData pair0218 2130 = true :=
  row_decoded_column integerGrams directData pair0218 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair2130 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0218 pair2130 3 23 50 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0218.permutations
    pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair2130 218 2130 162 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 55 23 17 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0251 ordered_query3708 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 55 50 23 179 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0256 ordered_query3373 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 50 55 3 179 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1591 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    55 50 3 17 1 8 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0333 (by decide +kernel) )) scalar063_03)

theorem coefficient_0218_2255 :
    rowColumnCheck integerGrams directData pair0218 2255 = true :=
  row_decoded_column integerGrams directData pair0218 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0218 pair2255 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0218 pair2255 3 23 60 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0218.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair0218 pair2255 218 2255 162 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0218
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 65 23 16 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0261 ordered_query4378 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 65 60 23 178 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0266 ordered_query4043 First066Data.first066_mixed_map178
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 60 65 3 178 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1601 ordered_query4358 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 65 60 3 16 1 8 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1606 ordered_query4023 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333 (by decide +kernel) )) scalar063_03)

theorem coefficient_0219_0025 :
    rowColumnCheck integerGrams directData pair0219 25 = true :=
  row_decoded_column integerGrams directData pair0219 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0025 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair0025 3 24 0 25 0 0 0 0 0 pair_query0219.permutations pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair0025 219 25 170 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    25 24 128 1 10 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0425 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 0 24 42 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query0024 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 0 25 3 42 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1608 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 0 3 128 1 35 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_0092 :
    rowColumnCheck integerGrams directData pair0219 92 = true :=
  row_decoded_column integerGrams directData pair0219 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0092 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0219 pair0092 3 24 1 26 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0219.permutations
    pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData pair0219 pair0092 219 92 170 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0219 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 26 24 136 1 30 35 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 1 24 34 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0227 ordered_query0091 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 26 3 34 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1609 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 26 1 3 136 1 25 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1634 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1020 (by decide +kernel) )) scalar030_02)

theorem coefficient_0219_0154 :
    rowColumnCheck integerGrams directData pair0219 154 = true :=
  row_decoded_column integerGrams directData pair0219 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair0154 3 24 2 23 0 0 0 0 0 pair_query0219.permutations pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair0154 219 154 170 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    23 24 8 1 30 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1205 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 23 2 24 162 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query0158 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 2 23 3 162 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1610 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 2 3 8 1 15 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0620 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_0219 :
    rowColumnCheck integerGrams directData pair0219 219 = true :=
  row_decoded_column integerGrams directData pair0219 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0219 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0219 pair0219 3 24 3 24 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0219.permutations
    pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData pair0219 pair0219 219 219 170 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0219
    pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 24 24 0 0 3 24 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0225 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 24 3 24 170 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0225 ordered_query0225 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 3 24 3 170 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1611 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    24 3 3 0 0 24 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1632 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1611 (by decide +kernel) )) scalar047_03)

theorem coefficient_0219_0408 :
    rowColumnCheck integerGrams directData pair0219 408 = true :=
  row_decoded_column integerGrams directData pair0219 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0408 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair0408 3 24 6 27 0 0 0 0 0 pair_query0219.permutations pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair0408 219 408 170 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    27 24 12 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 27 6 24 166 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 27 3 166 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1614 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 6 3 12 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_0643 :
    rowColumnCheck integerGrams directData pair0219 643 = true :=
  row_decoded_column integerGrams directData pair0219 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0643 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair0643 3 24 10 28 0 0 0 0 0 pair_query0219.permutations pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair0643 219 643 170 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 28 24 76 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 10 24 230 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 28 3 230 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1618 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 10 3 76 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_0862 :
    rowColumnCheck integerGrams directData pair0219 862 = true :=
  row_decoded_column integerGrams directData pair0219 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0862 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair0862 3 24 14 29 0 0 0 0 0 pair_query0219.permutations pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair0862 219 862 170 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 29 24 72 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 14 24 226 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query0962 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 14 29 3 226 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1622 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 14 3 72 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_0968 :
    rowColumnCheck integerGrams directData pair0219 968 = true :=
  row_decoded_column integerGrams directData pair0219 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair0968 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0219 pair0968 3 24 16 32 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0219.permutations
    pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData pair0219 pair0968 219 968 170 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0219
    pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 32 24 130 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0217 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 16 24 40 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0233 ordered_query1096 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 16 32 3 40 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1624 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 32 16 3 130 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1640 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0219_1019 :
    rowColumnCheck integerGrams directData pair0219 1019 = true :=
  row_decoded_column integerGrams directData pair0219 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1019 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair1019 3 24 17 33 0 0 0 0 0 pair_query0219.permutations pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair1019 219 1019 170 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 33 24 138 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 17 24 32 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 33 3 32 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1625 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 17 3 138 2 22 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1641 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_1065 :
    rowColumnCheck integerGrams directData pair0219 1065 = true :=
  row_decoded_column integerGrams directData pair0219 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1065 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219
    pair1065 3 24 18 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0219.permutations pair_query1065.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0219 pair1065 219 1065 170 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1065
    holo_map170 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 18 30 24 10 2 9 24 28 1 1 34243527198477718498674462165 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0219 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    30 18 24 160 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1230 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 18 30 3 160 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query1626 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 30 18 3 10 2 21 18 28 1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1638 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_01)

theorem coefficient_0219_1114 :
    rowColumnCheck integerGrams directData pair0219 1114 = true :=
  row_decoded_column integerGrams directData pair0219 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1114 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair1114 3 24 19 31 0 0 0 0 0 pair_query0219.permutations pair_query1114.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair1114 219 1114 170 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1114 holo_map170 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 31 24 2 1 3 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 31 19 24 168 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query1297 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 19 31 3 168 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1627 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 19 3 2 1 21 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1639 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_1878 :
    rowColumnCheck integerGrams directData pair0219 1878 = true :=
  row_decoded_column integerGrams directData pair0219 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair1878 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair1878 3 24 39 45 0 0 0 0 0 pair_query0219.permutations pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair1878 219 1878 170 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 45 24 9 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query3039 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 39 24 163 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query2637 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 39 45 3 163 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1647 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 45 39 3 9 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1653 ordered_query2616 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_2113 :
    rowColumnCheck integerGrams directData pair0219 2113 = true :=
  row_decoded_column integerGrams directData pair0219 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair2113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair2113 3 24 49 55 0 0 0 0 0 pair_query0219.permutations pair_query2113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair2113 219 2113 170 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query2113 holo_map170 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 55 24 25 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3709 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 49 24 179 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query3307 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 49 55 3 179 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1657 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 55 49 3 25 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1663 ordered_query3286 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0219_2248 :
    rowColumnCheck integerGrams directData pair0219 2248 = true :=
  row_decoded_column integerGrams directData pair0219 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0219 pair2248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0219 pair2248 3 24 59 65 0 0 0 0 0 pair_query0219.permutations pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0219 pair2248 219 2248 170 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0219 pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 65 24 24 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query4379 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 59 24 178 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query3977 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 59 65 3 178 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1667 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 65 59 3 24 2 6 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1673 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
