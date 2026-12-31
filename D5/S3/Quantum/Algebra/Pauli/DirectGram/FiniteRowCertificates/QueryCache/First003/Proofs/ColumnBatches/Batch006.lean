/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch006.coefficient_0225_1059
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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

theorem coefficient_0225_1059 :
    rowColumnCheck integerGrams directData pair0225 1059 = true :=
  row_decoded_column integerGrams directData pair0225 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair1059 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0225
    pair1059 3 30 18 24 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0225.permutations pair_query1059.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0225 pair1059 225 1059 160 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0225 pair_query1059 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 18 24 30 10 2 9 21 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0219 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24 18 30 170 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0225 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 24 3 170 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2028 ordered_query1611
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 24 18 3 10 2 24 18 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2034 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )) scalar056_00)

theorem coefficient_0225_1106 :
    rowColumnCheck integerGrams directData pair0225 1106 = true :=
  row_decoded_column integerGrams directData pair0225 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair1106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0225 pair1106 3 30 19 23 0 0 0 0 0 pair_query0225.permutations pair_query1106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0225 pair1106 225 1106 160 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0225 pair_query1106 holo_map160 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 23 30 2 1 3 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 23 19 30 162 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 23 3 162 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 19 3 2 1 30 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2033 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) )) scalar065_10)

theorem coefficient_0225_1906 :
    rowColumnCheck integerGrams directData pair0225 1906 = true :=
  row_decoded_column integerGrams directData pair0225 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair1906 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0225 pair1906 3 30 40 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0225.permutations
    pair_query1906.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair1906 225 1906 160 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query1906 holo_map160 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 40 46 30 1 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0241 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 46 40 30 161 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0247 ordered_query2710 First066Data.first066_mixed_map161
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 40 46 3 161 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2050 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 46 40 3 1 1 9 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2056 ordered_query2683 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373 (by decide +kernel) )) scalar063_03)

theorem coefficient_0225_2131 :
    rowColumnCheck integerGrams directData pair0225 2131 = true :=
  row_decoded_column integerGrams directData pair0225 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair2131 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0225 pair2131 3 30 50 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0225.permutations
    pair_query2131.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair2131 225 2131 160 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query2131 holo_map160 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 56 30 17 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0251 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 56 50 30 177 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0257 ordered_query3380 First066Data.first066_mixed_map177
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 50 56 3 177 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2060 ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 50 3 17 1 9 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2066 ordered_query3353 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373 (by decide +kernel) )) scalar063_03)

theorem coefficient_0225_2256 :
    rowColumnCheck integerGrams directData pair0225 2256 = true :=
  row_decoded_column integerGrams directData pair0225 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair2256 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0225 pair2256 3 30 60 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0225.permutations
    pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair2256 225 2256 160 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 66 30 16 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0261 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 66 60 30 176 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0267 ordered_query4050 First066Data.first066_mixed_map176
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 60 66 3 176 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2070 ordered_query4425 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 60 3 16 1 9 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2076 ordered_query4023 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373 (by decide +kernel) )) scalar063_03)

theorem coefficient_0226_0032 :
    rowColumnCheck integerGrams directData pair0226 32 = true :=
  row_decoded_column integerGrams directData pair0226 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0032 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair0032 3 31 0 32 0 0 0 0 0 pair_query0226.permutations pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair0032 226 32 168 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    32 31 128 1 10 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 0 31 40 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 32 3 40 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2077 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 0 3 128 1 36 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2109 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_0099 :
    rowColumnCheck integerGrams directData pair0226 99 = true :=
  row_decoded_column integerGrams directData pair0226 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0099 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0226 pair0099 3 31 1 33 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0226.permutations
    pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData pair0226 pair0099 226 99 168 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0226 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 33 31 136 1 30 36 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 1 31 32 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0234 ordered_query0098 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 33 3 32 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2078 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 33 1 3 136 1 26 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2110 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1060 (by decide +kernel) )) scalar030_02)

theorem coefficient_0226_0161 :
    rowColumnCheck integerGrams directData pair0226 161 = true :=
  row_decoded_column integerGrams directData pair0226 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0161 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair0161 3 31 2 30 0 0 0 0 0 pair_query0226.permutations pair_query0161.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair0161 226 161 168 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0161 holo_map168 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    30 31 8 1 30 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1206 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 30 2 31 160 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 30 3 160 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query2013 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 2 3 8 1 16 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107
    ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0660 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_0226 :
    rowColumnCheck integerGrams directData pair0226 226 = true :=
  row_decoded_column integerGrams directData pair0226 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0226 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0226 pair0226 3 31 3 31 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0226.permutations
    pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData pair0226 pair0226 226 226 168 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0226
    pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 31 31 0 0 3 31 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0232 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 31 3 31 168 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0232 ordered_query0232 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 31 3 168 2 18 18 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2080 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 31 3 3 0 0 31 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2108 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2080 (by decide +kernel) )) scalar047_03)

theorem coefficient_0226_0415 :
    rowColumnCheck integerGrams directData pair0226 415 = true :=
  row_decoded_column integerGrams directData pair0226 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0415 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair0415 3 31 6 34 0 0 0 0 0 pair_query0226.permutations pair_query0415.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair0415 226 415 168 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0415 holo_map168 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    34 31 12 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 34 6 31 164 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 34 3 164 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2083 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 6 3 12 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2111 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_0650 :
    rowColumnCheck integerGrams directData pair0226 650 = true :=
  row_decoded_column integerGrams directData pair0226 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0650 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair0650 3 31 10 35 0 0 0 0 0 pair_query0226.permutations pair_query0650.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair0650 226 650 168 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0650 holo_map168 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 35 31 76 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 10 31 228 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 35 3 228 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2087 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 10 3 76 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2112 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_0869 :
    rowColumnCheck integerGrams directData pair0226 869 = true :=
  row_decoded_column integerGrams directData pair0226 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0869 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair0869 3 31 14 36 0 0 0 0 0 pair_query0226.permutations pair_query0869.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair0869 226 869 168 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0869 holo_map168 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 36 31 72 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 14 31 224 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 36 3 224 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2091 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 14 3 72 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2113 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_0961 :
    rowColumnCheck integerGrams directData pair0226 961 = true :=
  row_decoded_column integerGrams directData pair0226 pair0961 961 pair_query0961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair0961 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226
    pair0961 3 31 16 25 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0226.permutations pair_query0961.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0226 pair0961 226 961 168 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0226 pair_query0961
    holo_map168 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 25 31 130 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0217 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 16 31 42 2 9 20 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 25 3 42 2 25 18 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2093
    ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 16 3 130 2 27 10 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2102 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0226_1012 :
    rowColumnCheck integerGrams directData pair0226 1012 = true :=
  row_decoded_column integerGrams directData pair0226 pair1012 1012 pair_query1012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair1012 3 31 17 26 0 0 0 0 0 pair_query0226.permutations pair_query1012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair1012 226 1012 168 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1012 holo_map168 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 26 31 138 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 17 31 34 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 26 3 34 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 17 3 138 2 26 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_1058 :
    rowColumnCheck integerGrams directData pair0226 1058 = true :=
  row_decoded_column integerGrams directData pair0226 pair1058 1058 pair_query1058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1058 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0226 pair1058 3 31 18 23 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0226.permutations
    pair_query1058.permutations (row_hnum_of_cached_queries integerGrams directData pair0226 pair1058 226 1058 168 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0226
    pair_query1058 holo_map168 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 18 23 31 10 2 9 20 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0219 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    23 18 31 162 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0224 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 23 3 162 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2095
    ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 18 3 10 2 25 18 28 1 1
    (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2100 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0226_1107 :
    rowColumnCheck integerGrams directData pair0226 1107 = true :=
  row_decoded_column integerGrams directData pair0226 pair1107 1107 pair_query1107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1107 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair1107 3 31 19 24 0 0 0 0 0 pair_query0226.permutations pair_query1107.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair1107 226 1107 168 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1107 holo_map168 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 24 31 2 1 3 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 24 19 31 170 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 24 3 170 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2096 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 19 3 2 1 31 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_1879 :
    rowColumnCheck integerGrams directData pair0226 1879 = true :=
  row_decoded_column integerGrams directData pair0226 pair1879 1879 pair_query1879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair1879 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair1879 3 31 39 46 0 0 0 0 0 pair_query0226.permutations pair_query1879.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair1879 226 1879 168 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query1879 holo_map168 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 46 31 9 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 39 31 161 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39 46 3 161 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2116 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46 39 3 9 2 7 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2123 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_2114 :
    rowColumnCheck integerGrams directData pair0226 2114 = true :=
  row_decoded_column integerGrams directData pair0226 pair2114 2114 pair_query2114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair2114 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair2114 3 31 49 56 0 0 0 0 0 pair_query0226.permutations pair_query2114.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair2114 226 2114 168 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query2114 holo_map168 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 56 31 25 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 49 31 177 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query3314 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 49 56 3 177 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2126 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56 49 3 25 2 7 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2133 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0226_2249 :
    rowColumnCheck integerGrams directData pair0226 2249 = true :=
  row_decoded_column integerGrams directData pair0226 pair2249 2249 pair_query2249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0226 pair2249 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0226 pair2249 3 31 59 66 0 0 0 0 0 pair_query0226.permutations pair_query2249.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0226 pair2249 226 2249 168 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0226 pair_query2249 holo_map168 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 66 31 24 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 59 31 176 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 59 66 3 176 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2136 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66 59 3 24 2 7 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2143 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_0031 :
    rowColumnCheck integerGrams directData pair0227 31 = true :=
  row_decoded_column integerGrams directData pair0227 pair0031 31 pair_query0031.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0031 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair0031 3 32 0 31 0 0 0 0 0 pair_query0227.permutations pair_query0031.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair0031 227 31 40 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0031 holo_map040 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 31
    32 128 1 10 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0436 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 31 0 32 168 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 31 3 168 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2144 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 0 3 128 1 26 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2175 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1040 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_0096 :
    rowColumnCheck integerGrams directData pair0227 96 = true :=
  row_decoded_column integerGrams directData pair0227 pair0096 96 pair_query0096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0096 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair0096 3 32 1 30 0 0 0 0 0 pair_query0227.permutations pair_query0096.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair0096 227 96 40 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 30
    32 136 1 30 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1206 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 30 1 32 160 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 30 3 160 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query2013
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 1 3 136 1 16 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2174 ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0660 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_0164 :
    rowColumnCheck integerGrams directData pair0227 164 = true :=
  row_decoded_column integerGrams directData pair0227 pair0164 164 pair_query0164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0164 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0227 pair0164 3 32 2 33 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0227.permutations
    pair_query0164.permutations (row_hnum_of_cached_queries integerGrams directData pair0227 pair0164 227 164 40 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0227
    pair_query0164 holo_map040 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 33 32 8 1 30 36 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    33 2 32 32 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0234 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 33 3 32 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2146 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 33 2 3 8 1 26 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2177 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1060 (by decide +kernel) )) scalar030_02)

theorem coefficient_0227_0227 :
    rowColumnCheck integerGrams directData pair0227 227 = true :=
  row_decoded_column integerGrams directData pair0227 pair0227 227 pair_query0227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0227 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0227 pair0227 3 32 3 32 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0227.permutations
    pair_query0227.permutations (row_hnum_of_cached_queries integerGrams directData pair0227 pair0227 227 227 40 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0227
    pair_query0227 holo_map040 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 32 32 0 0 3 32 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0233 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 32 3 32 40 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0233 ordered_query0233 First066Data.first066_mixed_map040
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 3 32 3 40 2 18 18 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2147 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 32 3 3 0 0 32 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2176 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2147 (by decide +kernel) )) scalar047_03)

theorem coefficient_0227_0354 :
    rowColumnCheck integerGrams directData pair0227 354 = true :=
  row_decoded_column integerGrams directData pair0227 pair0354 354 pair_query0354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0354 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair0354 3 32 5 34 0 0 0 0 0 pair_query0227.permutations pair_query0354.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair0354 227 354 40 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0354 holo_map040 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 34
    32 140 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 5 32 164 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 34 3 164 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2149 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 5 3 140 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2178 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_0593 :
    rowColumnCheck integerGrams directData pair0227 593 = true :=
  row_decoded_column integerGrams directData pair0227 pair0593 593 pair_query0593.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0593 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair0593 3 32 9 35 0 0 0 0 0 pair_query0227.permutations pair_query0593.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair0593 227 593 40 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0593 holo_map040 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 35
    32 204 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 9 32 228 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 35 3 228 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2153 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 9 3 204 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_0816 :
    rowColumnCheck integerGrams directData pair0227 816 = true :=
  row_decoded_column integerGrams directData pair0227 pair0816 816 pair_query0816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0816 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair0816 3 32 13 36 0 0 0 0 0 pair_query0227.permutations pair_query0816.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair0816 227 816 40 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query0816 holo_map040 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 36
    32 200 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 13 32 224 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 36 3 224 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2157 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 13 3 200 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2180 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_0960 :
    rowColumnCheck integerGrams directData pair0227 960 = true :=
  row_decoded_column integerGrams directData pair0227 pair0960 960 pair_query0960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair0960 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0227 pair0960 3 32 16 24 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0227.permutations
    pair_query0960.permutations (row_hnum_of_cached_queries integerGrams directData pair0227 pair0960 227 960 40 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0227
    pair_query0960 holo_map040 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 24 32 130 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0217 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    24 16 32 170 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0225 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 24 3 170 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2160 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    24 16 3 130 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2168 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0738 (by decide +kernel) )) scalar047_00)

theorem coefficient_0227_1009 :
    rowColumnCheck integerGrams directData pair0227 1009 = true :=
  row_decoded_column integerGrams directData pair0227 pair1009 1009 pair_query1009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1009 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227
    pair1009 3 32 17 23 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0227.permutations pair_query1009.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0227 pair1009 227 1009 40 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1009 holo_map040
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17 23 32 138 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0218 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 17 32 162 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0224 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 23 3 162 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2161 ordered_query1544 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 17 3 138 2 25 18 28 1 (-1) (-34242231940427512342629963675)
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2167 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )) scalar030_01)

theorem coefficient_0227_1061 :
    rowColumnCheck integerGrams directData pair0227 1061 = true :=
  row_decoded_column integerGrams directData pair0227 pair1061 1061 pair_query1061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1061 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair1061 3 32 18 26 0 0 0 0 0 pair_query0227.permutations pair_query1061.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair1061 227 1061 40 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1061 holo_map040 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 26 32 10 2 9 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 18 32 34 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 26 3 34 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 18 3 10 2 26 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2170 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_1108 :
    rowColumnCheck integerGrams directData pair0227 1108 = true :=
  row_decoded_column integerGrams directData pair0227 pair1108 1108 pair_query1108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1108 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair1108 3 32 19 25 0 0 0 0 0 pair_query0227.permutations pair_query1108.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair1108 227 1108 40 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1108 holo_map040 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 25 32 2 1 3 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 19 32 42 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 25 3 42 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2163 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 19 3 2 1 32 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_1851 :
    rowColumnCheck integerGrams directData pair0227 1851 = true :=
  row_decoded_column integerGrams directData pair0227 pair1851 1851 pair_query1851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair1851 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair1851 3 32 38 46 0 0 0 0 0 pair_query0227.permutations pair_query1851.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair1851 227 1851 40 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query1851 holo_map040 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38
    46 32 137 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 38 32 161 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2578 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 38 46 3 161 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2182 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 38 3 137 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2190 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_2096 :
    rowColumnCheck integerGrams directData pair0227 2096 = true :=
  row_decoded_column integerGrams directData pair0227 pair2096 2096 pair_query2096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair2096 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair2096 3 32 48 56 0 0 0 0 0 pair_query0227.permutations pair_query2096.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair2096 227 2096 40 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query2096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    56 32 153 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 48 32 177 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query3248 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 48 56 3 177 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2192 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 56 48 3 153 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2200 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0227_2241 :
    rowColumnCheck integerGrams directData pair0227 2241 = true :=
  row_decoded_column integerGrams directData pair0227 pair2241 2241 pair_query2241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0227 pair2241 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0227 pair2241 3 32 58 66 0 0 0 0 0 pair_query0227.permutations pair_query2241.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0227 pair2241 227 2241 40 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0227 pair_query2241 holo_map040 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58
    66 32 152 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 58 32 176 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query3918 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 58 66 3 176 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2202 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66 58 3 152 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2210 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_0030 :
    rowColumnCheck integerGrams directData pair0228 30 = true :=
  row_decoded_column integerGrams directData pair0228 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0228 pair0030 3 33 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0228.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair0228 pair0030 228 30 32 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0228
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 30 33 128 1 10 6 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    30 0 33 160 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0231 ordered_query0033 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 30 3 160 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query2211 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 30 0 3 128 1 16 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2241 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0640 (by decide +kernel) )) scalar057_05)

theorem coefficient_0228_0097 :
    rowColumnCheck integerGrams directData pair0228 97 = true :=
  row_decoded_column integerGrams directData pair0228 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0097 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0228 pair0097 3 33 1 31 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0228.permutations
    pair_query0097.permutations (row_hnum_of_cached_queries integerGrams directData pair0228 pair0097 228 97 32 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0228
    pair_query0097 holo_map032 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 31 33 136 1 30 26 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 31 1 33 168 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0232 ordered_query0100
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 31 3 168 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2212 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 1 3 136 1 36 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2242
    ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_0228_0163 :
    rowColumnCheck integerGrams directData pair0228 163 = true :=
  row_decoded_column integerGrams directData pair0228 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0163 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0228 pair0163 3 33 2 32 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0228.permutations
    pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData pair0228 pair0163 228 163 32 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0228
    pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 32 33 8 1 30 26 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 2 33 40 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0233 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 32 3 40 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2213 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 32 2 3 8 1 36 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2243 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_0228_0228 :
    rowColumnCheck integerGrams directData pair0228 228 = true :=
  row_decoded_column integerGrams directData pair0228 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0228 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0228 pair0228 3 33 3 33 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0228.permutations
    pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData pair0228 pair0228 228 228 32 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0228
    pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 33 33 0 0 3 33 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0234 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 33 3 33 32 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0234 ordered_query0234 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 33 3 32 1 13 13 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2214 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 33 3 3 0 0 33 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2244 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2214 (by decide +kernel) )) scalar057_06)

theorem coefficient_0228_0292 :
    rowColumnCheck integerGrams directData pair0228 292 = true :=
  row_decoded_column integerGrams directData pair0228 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228
    pair0292 3 33 4 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0228.permutations pair_query0292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0228 pair0292 228 292 32 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0292 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 34 33 132 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 34 4 33 164 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0235 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 33 4 34 3 164 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2215 ordered_query2281 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 4 3 132 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2245 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0228_0535 :
    rowColumnCheck integerGrams directData pair0228 535 = true :=
  row_decoded_column integerGrams directData pair0228 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0535 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228
    pair0535 3 33 8 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0228.permutations pair_query0535.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0228 pair0535 228 535 32 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0535 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 35 33 196 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 35 8 33 228 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0236 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 33 8 35 3 228 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2219 ordered_query2348 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 8 3 196 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0228_0762 :
    rowColumnCheck integerGrams directData pair0228 762 = true :=
  row_decoded_column integerGrams directData pair0228 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0762 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228
    pair0762 3 33 12 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0228.permutations pair_query0762.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0228 pair0762 228 762 32 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0762 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 36 33 192 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 36 12 33 224 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0237 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 33 12 36 3 224 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2223 ordered_query2415 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 12 3 192 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2247 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0228_0959 :
    rowColumnCheck integerGrams directData pair0228 959 = true :=
  row_decoded_column integerGrams directData pair0228 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair0959 3 33 16 23 0 0 0 0 0 pair_query0228.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair0959 228 959 32 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    16 23 33 130 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 23 16 33 162 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 23 3 162 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 16 3 130 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2234 ordered_query1075 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1010 :
    rowColumnCheck integerGrams directData pair0228 1010 = true :=
  row_decoded_column integerGrams directData pair0228 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair1010 3 33 17 24 0 0 0 0 0 pair_query0228.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair1010 228 1010 32 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 24 33 138 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 24 17 33 170 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 24 3 170 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2228 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 17 3 138 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2235 ordered_query1142
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1060 :
    rowColumnCheck integerGrams directData pair0228 1060 = true :=
  row_decoded_column integerGrams directData pair0228 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair1060 3 33 18 25 0 0 0 0 0 pair_query0228.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair1060 228 1060 32 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 25 33 10 2 9 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 18 33 42 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 25 3 42 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2229 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 25 18 3 10 2 27 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2236 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1109 :
    rowColumnCheck integerGrams directData pair0228 1109 = true :=
  row_decoded_column integerGrams directData pair0228 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair1109 3 33 19 26 0 0 0 0 0 pair_query0228.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair1109 228 1109 32 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 26 33 2 1 3 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 19 33 34 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 26 3 34 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 19 3 2 1 33 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2237 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1157 :
    rowColumnCheck integerGrams directData pair0228 1157 = true :=
  row_decoded_column integerGrams directData pair0228 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair1157 3 33 20 27 0 0 0 0 0 pair_query0228.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair1157 228 1157 32 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 27 33 134 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 20 33 166 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 27 3 166 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2231 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 20 3 134 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2238 ordered_query1343 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1204 :
    rowColumnCheck integerGrams directData pair0228 1204 = true :=
  row_decoded_column integerGrams directData pair0228 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair1204 3 33 21 28 0 0 0 0 0 pair_query0228.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair1204 228 1204 32 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    21 28 33 198 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 21 33 230 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 28 3 230 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2232 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 21 3 198 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2239 ordered_query1410 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1250 :
    rowColumnCheck integerGrams directData pair0228 1250 = true :=
  row_decoded_column integerGrams directData pair0228 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair1250 3 33 22 29 0 0 0 0 0 pair_query0228.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair1250 228 1250 32 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    22 29 33 194 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 22 33 226 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 29 3 226 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2233 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 22 3 194 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2240 ordered_query1477 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_1822 :
    rowColumnCheck integerGrams directData pair0228 1822 = true :=
  row_decoded_column integerGrams directData pair0228 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair1822 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228
    pair1822 3 33 37 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0228.permutations pair_query1822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0228 pair1822 228 1822 32 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0228 pair_query1822 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 46 33 129 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query3115 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 46 37 33 161 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2512 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 37 46 3 161 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2248
    ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 46 37 3 129 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2257 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0228_2003 :
    rowColumnCheck integerGrams directData pair0228 2003 = true :=
  row_decoded_column integerGrams directData pair0228 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair2003 3 33 44 45 0 0 0 0 0 pair_query0228.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair2003 228 2003 32 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    44 45 33 131 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query3048 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 44 33 163 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query2981 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 44 45 3 163 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2255 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 45 44 3 131 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2256 ordered_query2951 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_2077 :
    rowColumnCheck integerGrams directData pair0228 2077 = true :=
  row_decoded_column integerGrams directData pair0228 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair2077 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228
    pair2077 3 33 47 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0228.permutations pair_query2077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0228 pair2077 228 2077 32 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0228 pair_query2077 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 56 33 145 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3785 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 56 47 33 177 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0257 ordered_query3182 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 47 56 3 177 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2258
    ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 56 47 3 145 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2267 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0228_2188 :
    rowColumnCheck integerGrams directData pair0228 2188 = true :=
  row_decoded_column integerGrams directData pair0228 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair2188 3 33 54 55 0 0 0 0 0 pair_query0228.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair2188 228 2188 32 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    54 55 33 147 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query3718 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 54 33 179 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query3651 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 54 55 3 179 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2265 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 55 54 3 147 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2266 ordered_query3621 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0228_2232 :
    rowColumnCheck integerGrams directData pair0228 2232 = true :=
  row_decoded_column integerGrams directData pair0228 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair2232 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228
    pair2232 3 33 57 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0228.permutations pair_query2232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0228 pair2232 228 2232 32 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0228 pair_query2232 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 66 33 144 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0258 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 66
    57 33 176 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0267 ordered_query3852 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 57 66 3 176 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2268 ordered_query4425 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66
    57 3 144 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2277 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0228_2273 :
    rowColumnCheck integerGrams directData pair0228 2273 = true :=
  row_decoded_column integerGrams directData pair0228 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0228 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0228 pair2273 3 33 64 65 0 0 0 0 0 pair_query0228.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0228 pair2273 228 2273 32 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0228 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    64 65 33 146 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query4388 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 64 33 178 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query4321 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 64 65 3 178 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2275 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 65 64 3 146 3 6 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2276 ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0229_0229 :
    rowColumnCheck integerGrams directData pair0229 229 = true :=
  row_decoded_column integerGrams directData pair0229 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0229 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0229 pair0229 3 34 3 34 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0229.permutations
    pair_query0229.permutations (row_hnum_of_cached_queries integerGrams directData pair0229 pair0229 229 229 164 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0229
    pair_query0229 holo_map164 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 34 34 0 0 3 34 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0235 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 34 3 34 164 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0235 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 34 3 164 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2281 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    34 3 3 0 0 34 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2312 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2281 (by decide +kernel) )) scalar030_06)

theorem coefficient_0229_0291 :
    rowColumnCheck integerGrams directData pair0229 291 = true :=
  row_decoded_column integerGrams directData pair0229 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0291 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229
    pair0291 3 34 4 33 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0229.permutations pair_query0291.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0229 pair0291 229 291 164 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0229 pair_query0291 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 33 34 132 2 1 4 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 4 34 32 1 3 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0234 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 33 3 32 1 14 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2282
    ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 4 3 132 2 13 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2311 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0229_0352 :
    rowColumnCheck integerGrams directData pair0229 352 = true :=
  row_decoded_column integerGrams directData pair0229 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0352 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229 pair0352 3 34 5 32 0 0 0 0 0 pair_query0229.permutations pair_query0352.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0229 pair0352 229 352 164 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0229 pair_query0352 holo_map164 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    32 34 140 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 5 34 40 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query0369 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 5 32 3 40 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2283 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 5 3 140 2 13 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2310 ordered_query0338 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0229_0412 :
    rowColumnCheck integerGrams directData pair0229 412 = true :=
  row_decoded_column integerGrams directData pair0229 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0412 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229 pair0412 3 34 6 31 0 0 0 0 0 pair_query0229.permutations pair_query0412.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0229 pair0412 229 412 164 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0229 pair_query0412 holo_map164 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    31 34 12 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 31 6 34 168 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 31 3 168 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2284 ordered_query2080 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 6 3 12 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2309
    ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0229_0471 :
    rowColumnCheck integerGrams directData pair0229 471 = true :=
  row_decoded_column integerGrams directData pair0229 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0471 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229
    pair0471 3 34 7 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0229.permutations pair_query0471.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0229 pair0471 229 471 164 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0229 pair_query0471 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 30 34 4 1 3 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0208
    ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 7 34 160 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0231 ordered_query0503 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 7 30 3 160 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2285
    ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 7 3 4 1 16 13 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2308 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0229_0707 :
    rowColumnCheck integerGrams directData pair0229 707 = true :=
  row_decoded_column integerGrams directData pair0229 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0707 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229 pair0707 3 34 11 36 0 0 0 0 0 pair_query0229.permutations pair_query0707.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0229 pair0707 229 707 164 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0229 pair_query0707 holo_map164 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 36
    34 68 1 3 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 36 11 34 224 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 36 3 224 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2289 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 11 3 68 1 26 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2314 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0229_0920 :
    rowColumnCheck integerGrams directData pair0229 920 = true :=
  row_decoded_column integerGrams directData pair0229 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair0920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229 pair0920 3 34 15 35 0 0 0 0 0 pair_query0229.permutations pair_query0920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0229 pair0920 229 920 164 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0229 pair_query0920 holo_map164 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 35
    34 64 1 3 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 35 15 34 228 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query1039 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 35 3 228 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2293 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 15 3 64 1 36 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) )) scalar065_10)

theorem coefficient_0229_1110 :
    rowColumnCheck integerGrams directData pair0229 1110 = true :=
  row_decoded_column integerGrams directData pair0229 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair1110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229 pair1110 3 34 19 27 0 0 0 0 0 pair_query0229.permutations pair_query1110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0229 pair1110 229 1110 164 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0229 pair_query1110 holo_map164 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 27 34 2 1 3 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 19 34 166 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 27 3 166 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2297 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 19 3 2 1 34 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2305 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0229_1156 :
    rowColumnCheck integerGrams directData pair0229 1156 = true :=
  row_decoded_column integerGrams directData pair0229 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0229 pair1156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0229 pair1156 3 34 20 26 0 0 0 0 0 pair_query0229.permutations pair_query1156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0229 pair1156 229 1156 164 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0229 pair_query1156 holo_map164 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 26 34 134 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 20 34 34 1 3 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 26 3 34 1 34 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2298 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 20 3 134 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2304 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0230_0230 :
    rowColumnCheck integerGrams directData pair0230 230 = true :=
  row_decoded_column integerGrams directData pair0230 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0230 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0230 pair0230 3 35 3 35 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0230.permutations
    pair_query0230.permutations (row_hnum_of_cached_queries integerGrams directData pair0230 pair0230 230 230 228 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0230
    pair_query0230 holo_map228 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 35 35 0 0 3 35 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0236 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 35 3 35 228 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0236 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 35 3 228 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2348 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    35 3 3 0 0 35 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2380 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2348 (by decide +kernel) )) scalar030_06)

theorem coefficient_0230_0477 :
    rowColumnCheck integerGrams directData pair0230 477 = true :=
  row_decoded_column integerGrams directData pair0230 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0477 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230 pair0477 3 35 7 36 0 0 0 0 0 pair_query0230.permutations pair_query0477.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0230 pair0477 230 477 228 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0477 holo_map228 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    36 35 4 1 3 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 36 7 35 224 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 36 3 224 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2352 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 7 3 4 1 26 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0230_0533 :
    rowColumnCheck integerGrams directData pair0230 533 = true :=
  row_decoded_column integerGrams directData pair0230 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0533 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230
    pair0533 3 35 8 33 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0230.permutations pair_query0533.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0230 pair0533 230 533 228 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0533 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 33 35 196 2 1 4 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 8 35 32 1 3 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0234 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 33 3 32 1 15 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2353
    ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 8 3 196 2 13 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2378 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0230_0590 :
    rowColumnCheck integerGrams directData pair0230 590 = true :=
  row_decoded_column integerGrams directData pair0230 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0590 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230 pair0590 3 35 9 32 0 0 0 0 0 pair_query0230.permutations pair_query0590.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0230 pair0590 230 590 228 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0590 holo_map228 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9
    32 35 204 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 9 35 40 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 32 3 40 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2354 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 9 3 204 2 13 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2377 ordered_query0606 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0230_0646 :
    rowColumnCheck integerGrams directData pair0230 646 = true :=
  row_decoded_column integerGrams directData pair0230 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0646 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230 pair0646 3 35 10 31 0 0 0 0 0 pair_query0230.permutations pair_query0646.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0230 pair0646 230 646 228 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0646 holo_map228 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    31 35 76 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 31 10 35 168 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 31 3 168 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2355 ordered_query2080 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 10 3 76 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2376
    ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0230_0701 :
    rowColumnCheck integerGrams directData pair0230 701 = true :=
  row_decoded_column integerGrams directData pair0230 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0701 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230
    pair0701 3 35 11 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0230.permutations pair_query0701.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0230 pair0701 230 701 228 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0701 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 30 35 68 1 3 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0212 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 11 35 160 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0231 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 30 3 160 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2356
    ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 11 3 68 1 16 13 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2375 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0230_0919 :
    rowColumnCheck integerGrams directData pair0230 919 = true :=
  row_decoded_column integerGrams directData pair0230 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0919 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230 pair0919 3 35 15 34 0 0 0 0 0 pair_query0230.permutations pair_query0919.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0230 pair0919 230 919 228 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0919 holo_map228 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15
    34 35 64 1 3 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 15 35 164 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 34 3 164 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2360 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 15 3 64 1 26 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0230_1111 :
    rowColumnCheck integerGrams directData pair0230 1111 = true :=
  row_decoded_column integerGrams directData pair0230 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair1111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230 pair1111 3 35 19 28 0 0 0 0 0 pair_query0230.permutations pair_query1111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0230 pair1111 230 1111 228 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0230 pair_query1111 holo_map228 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 28 35 2 1 3 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 19 35 230 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 28 3 230 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2364 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 19 3 2 1 35 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
