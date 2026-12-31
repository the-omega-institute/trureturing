/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch005.coefficient_0530_1199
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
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

theorem coefficient_0530_1199 :
    rowColumnCheck integerGrams directData pair0530 1199 = true :=
  row_decoded_column integerGrams directData pair0530 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair1199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0530 pair1199 8 30 21 23 0 0 0 0 0 pair_query0530.permutations pair_query1199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0530 pair1199 530 1199 100 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0530 pair_query1199 holo_map100 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 23 30 2 1 5 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 23 21 30 102 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 23 8 102 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 21 8 2 1 30 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2033 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0530_1248 :
    rowColumnCheck integerGrams directData pair0530 1248 = true :=
  row_decoded_column integerGrams directData pair0530 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair1248 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0530 pair1248 8 30 22 27 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0530.permutations
    pair_query1248.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair1248 530 1248 100 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query1248 holo_map100 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 27 30 6 2 8 21 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0558 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    27 22 30 98 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0563 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 27 8 98 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2032 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    27 22 8 6 2 24 19 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2037 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) )) scalar056_12)

theorem coefficient_0530_1957 :
    rowColumnCheck integerGrams directData pair0530 1957 = true :=
  row_decoded_column integerGrams directData pair0530 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair1957 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0530 pair1957 8 30 42 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0530.permutations
    pair_query1957.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair1957 530 1957 100 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query1957 holo_map100 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 46 30 1 1 5 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0578 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 46 42 30 101 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0582 ordered_query2844 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 42 46 8 101 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2052 ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 46 42 8 1 1 9 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2056 ordered_query2822 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0375 (by decide +kernel) )) scalar063_03)

theorem coefficient_0530_2162 :
    rowColumnCheck integerGrams directData pair0530 2162 = true :=
  row_decoded_column integerGrams directData pair0530 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair2162 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0530 pair2162 8 30 52 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0530.permutations
    pair_query2162.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair2162 530 2162 100 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query2162 holo_map100 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 56 30 17 1 5 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0588 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 56 52 30 117 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0592 ordered_query3514 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 52 56 8 117 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2062 ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 52 8 17 1 9 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2066 ordered_query3492 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0375 (by decide +kernel) )) scalar063_03)

theorem coefficient_0530_2267 :
    rowColumnCheck integerGrams directData pair0530 2267 = true :=
  row_decoded_column integerGrams directData pair0530 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair2267 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0530 pair2267 8 30 62 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0530.permutations
    pair_query2267.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair2267 530 2267 100 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query2267 holo_map100 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 62 66 30 16 1 5 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0598 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 66 62 30 116 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0602 ordered_query4184 First066Data.first066_mixed_map116
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 62 66 8 116 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2072 ordered_query4430 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 62 8 16 1 9 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2076 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0375 (by decide +kernel) )) scalar063_03)

theorem coefficient_0531_0101 :
    rowColumnCheck integerGrams directData pair0531 101 = true :=
  row_decoded_column integerGrams directData pair0531 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0101 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531
    pair0101 8 31 1 35 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0531.permutations pair_query0101.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0531 pair0101 531 101 108 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0531 pair_query0101 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 35 31 76 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 1 31 32 1 5 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0571 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 35 8 32 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2078
    ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 1 8 76 2 4 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2112 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0531_0356 :
    rowColumnCheck integerGrams directData pair0531 356 = true :=
  row_decoded_column integerGrams directData pair0531 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0356 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531 pair0356 8 31 5 36 0 0 0 0 0 pair_query0531.permutations pair_query0356.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0531 pair0356 531 356 108 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0531 pair_query0356 holo_map108 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5
    36 31 72 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 5 31 36 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 36 8 36 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2082 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 5 8 72 2 4 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2113 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0531_0531 :
    rowColumnCheck integerGrams directData pair0531 531 = true :=
  row_decoded_column integerGrams directData pair0531 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0531 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0531 pair0531 8 31 8 31 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0531.permutations
    pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData pair0531 pair0531 531 531 108 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0531
    pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 31 31 0 0 8 31 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0567 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 31 8 31 108 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0567 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 31 8 108 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2085 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    31 8 8 0 0 31 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2108 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2085 (by decide +kernel) )) scalar030_06)

theorem coefficient_0531_0588 :
    rowColumnCheck integerGrams directData pair0531 588 = true :=
  row_decoded_column integerGrams directData pair0531 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0588 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531
    pair0588 8 31 9 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0531.permutations pair_query0588.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0531 pair0588 531 588 108 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0531 pair_query0588 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 30 31 8 1 2 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0545
    ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 9 31 100 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0566 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 30 8 100 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2086
    ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 9 8 8 1 16 12 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2107 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0531_0648 :
    rowColumnCheck integerGrams directData pair0531 648 = true :=
  row_decoded_column integerGrams directData pair0531 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0648 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531 pair0648 8 31 10 33 0 0 0 0 0 pair_query0531.permutations pair_query0648.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0531 pair0648 531 648 108 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0531 pair_query0648 holo_map108 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 33
    31 136 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 10 31 228 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 33 8 228 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2087 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 10 8 136 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0531_0703 :
    rowColumnCheck integerGrams directData pair0531 703 = true :=
  row_decoded_column integerGrams directData pair0531 pair0703 703 pair_query0703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0703 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531 pair0703 8 31 11 32 0 0 0 0 0 pair_query0531.permutations pair_query0703.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0531 pair0703 531 703 108 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0531 pair_query0703 holo_map108 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 32
    31 128 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 11 31 236 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 32 8 236 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2088 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 11 8 128 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0531_0814 :
    rowColumnCheck integerGrams directData pair0531 814 = true :=
  row_decoded_column integerGrams directData pair0531 pair0814 814 pair_query0814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair0814 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531 pair0814 8 31 13 34 0 0 0 0 0 pair_query0531.permutations pair_query0814.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0531 pair0814 531 814 108 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0531 pair_query0814 holo_map108 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    34 31 12 2 20 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 13 31 96 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 34 8 96 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2090 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 13 8 12 2 4 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2111 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0531_1014 :
    rowColumnCheck integerGrams directData pair0531 1014 = true :=
  row_decoded_column integerGrams directData pair0531 pair1014 1014 pair_query1014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair1014 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531 pair1014 8 31 17 28 0 0 0 0 0 pair_query0531.permutations pair_query1014.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0531 pair1014 531 1014 108 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0531 pair_query1014 holo_map108 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 28 31 78 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 17 31 34 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 28 8 34 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 17 8 78 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2105 ordered_query1147 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0531_1200 :
    rowColumnCheck integerGrams directData pair0531 1200 = true :=
  row_decoded_column integerGrams directData pair0531 pair1200 1200 pair_query1200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0531 pair1200 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0531 pair1200 8 31 21 24 0 0 0 0 0 pair_query0531.permutations pair_query1200.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0531 pair1200 531 1200 108 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0531 pair_query1200 holo_map108 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 24 31 2 1 5 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 24 21 31 110 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 24 8 110 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2098 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 21 8 2 1 31 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) )) scalar065_10)

theorem coefficient_0532_0166 :
    rowColumnCheck integerGrams directData pair0532 166 = true :=
  row_decoded_column integerGrams directData pair0532 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0166 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532
    pair0166 8 32 2 35 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0532.permutations pair_query0166.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0532 pair0166 532 166 236 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0166 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 35 32 204 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 2 32 32 1 5 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0571 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 35 8 32 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2146
    ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 2 8 204 2 4 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0532_0417 :
    rowColumnCheck integerGrams directData pair0532 417 = true :=
  row_decoded_column integerGrams directData pair0532 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0417 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532 pair0417 8 32 6 36 0 0 0 0 0 pair_query0532.permutations pair_query0417.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0532 pair0417 532 417 236 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0417 holo_map236 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6
    36 32 200 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 6 32 36 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 36 8 36 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2150 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 6 8 200 2 4 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2180 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0532_0532 :
    rowColumnCheck integerGrams directData pair0532 532 = true :=
  row_decoded_column integerGrams directData pair0532 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0532 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0532 pair0532 8 32 8 32 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0532.permutations
    pair_query0532.permutations (row_hnum_of_cached_queries integerGrams directData pair0532 pair0532 532 532 236 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0532
    pair_query0532 holo_map236 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 32 32 0 0 8 32 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0568 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 32 8 32 236 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0568 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 32 8 236 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2152 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    32 8 8 0 0 32 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2176 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2152 (by decide +kernel) )) scalar030_06)

theorem coefficient_0532_0591 :
    rowColumnCheck integerGrams directData pair0532 591 = true :=
  row_decoded_column integerGrams directData pair0532 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532 pair0591 8 32 9 33 0 0 0 0 0 pair_query0532.permutations pair_query0591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0532 pair0591 532 591 236 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0591 holo_map236 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    33 32 8 1 2 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 33 9 32 228 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 33 8 228 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2153 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 9 8 8 1 26 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0532_0645 :
    rowColumnCheck integerGrams directData pair0532 645 = true :=
  row_decoded_column integerGrams directData pair0532 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0645 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532
    pair0645 8 32 10 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0532.permutations pair_query0645.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0532 pair0645 532 645 236 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0645 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 30 32 136 1 2 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0546 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 10 32 100 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0566 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 30 8 100 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2154
    ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 10 8 136 1 16 12
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2174 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0532_0702 :
    rowColumnCheck integerGrams directData pair0532 702 = true :=
  row_decoded_column integerGrams directData pair0532 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0702 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532 pair0702 8 32 11 31 0 0 0 0 0 pair_query0532.permutations pair_query0702.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0532 pair0702 532 702 236 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0702 holo_map236 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    31 32 128 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 31 11 32 108 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 31 8 108 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2155 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 11 8 128 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0532_0867 :
    rowColumnCheck integerGrams directData pair0532 867 = true :=
  row_decoded_column integerGrams directData pair0532 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair0867 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532 pair0867 8 32 14 34 0 0 0 0 0 pair_query0532.permutations pair_query0867.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0532 pair0867 532 867 236 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0532 pair_query0867 holo_map236 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    34 32 140 2 20 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 14 32 96 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 34 8 96 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2158 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 14 8 140 2 4 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2178 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0532_1063 :
    rowColumnCheck integerGrams directData pair0532 1063 = true :=
  row_decoded_column integerGrams directData pair0532 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair1063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532 pair1063 8 32 18 28 0 0 0 0 0 pair_query0532.permutations pair_query1063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0532 pair1063 532 1063 236 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0532 pair_query1063 holo_map236 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    18 28 32 206 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 18 32 34 1 5 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 28 8 34 1 32 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 18 8 206 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2172 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0532_1201 :
    rowColumnCheck integerGrams directData pair0532 1201 = true :=
  row_decoded_column integerGrams directData pair0532 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0532 pair1201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0532 pair1201 8 32 21 25 0 0 0 0 0 pair_query0532.permutations pair_query1201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0532 pair1201 532 1201 236 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0532 pair_query1201 holo_map236 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 25 32 2 1 5 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 25 21 32 238 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 25 8 238 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2165 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 21 8 2 1 32 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0533_0230 :
    rowColumnCheck integerGrams directData pair0533 230 = true :=
  row_decoded_column integerGrams directData pair0533 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0230 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533
    pair0230 8 33 3 35 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0533.permutations pair_query0230.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0533 pair0230 533 230 228 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0230 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 35 33 196 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 3 33 32 1 5 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0571 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 35 8 32 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2214
    ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 3 8 196 2 4 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0533_0477 :
    rowColumnCheck integerGrams directData pair0533 477 = true :=
  row_decoded_column integerGrams directData pair0533 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0477 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533 pair0477 8 33 7 36 0 0 0 0 0 pair_query0533.permutations pair_query0477.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0533 pair0477 533 477 228 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0477 holo_map228 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7
    36 33 192 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 7 33 36 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 36 8 36 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2218 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 7 8 192 2 4 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2247 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0533_0533 :
    rowColumnCheck integerGrams directData pair0533 533 = true :=
  row_decoded_column integerGrams directData pair0533 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0533 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0533 pair0533 8 33 8 33 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0533.permutations
    pair_query0533.permutations (row_hnum_of_cached_queries integerGrams directData pair0533 pair0533 533 533 228 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0533
    pair_query0533 holo_map228 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 33 33 0 0 8 33 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0569 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 33 8 33 228 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0569 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 8 33 8 228 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2219 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    33 8 8 0 0 33 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2244 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2219 (by decide +kernel) )) scalar030_06)

theorem coefficient_0533_0590 :
    rowColumnCheck integerGrams directData pair0533 590 = true :=
  row_decoded_column integerGrams directData pair0533 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0590 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533 pair0590 8 33 9 32 0 0 0 0 0 pair_query0533.permutations pair_query0590.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0533 pair0590 533 590 228 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0590 holo_map228 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    32 33 8 1 2 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 32 9 33 236 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 32 8 236 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2220 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 9 8 8 1 36 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2243 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0533_0646 :
    rowColumnCheck integerGrams directData pair0533 646 = true :=
  row_decoded_column integerGrams directData pair0533 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0646 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533 pair0646 8 33 10 31 0 0 0 0 0 pair_query0533.permutations pair_query0646.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0533 pair0646 533 646 228 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0646 holo_map228 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    31 33 136 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 31 10 33 108 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 31 8 108 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2221 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 10 8 136 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2242 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0533_0701 :
    rowColumnCheck integerGrams directData pair0533 701 = true :=
  row_decoded_column integerGrams directData pair0533 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0701 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533
    pair0701 8 33 11 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0533.permutations pair_query0701.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0533 pair0701 533 701 228 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0701 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 30 33 128 1 2 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0547 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 11 33 100 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0566 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 30 8 100 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2222
    ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 11 8 128 1 16 12
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2241 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0533_0919 :
    rowColumnCheck integerGrams directData pair0533 919 = true :=
  row_decoded_column integerGrams directData pair0533 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair0919 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533 pair0919 8 33 15 34 0 0 0 0 0 pair_query0533.permutations pair_query0919.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0533 pair0919 533 919 228 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0533 pair_query0919 holo_map228 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    34 33 132 2 20 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 15 33 96 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 34 8 96 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2226 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 15 8 132 2 4 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2245 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )) scalar065_10)

theorem coefficient_0533_1111 :
    rowColumnCheck integerGrams directData pair0533 1111 = true :=
  row_decoded_column integerGrams directData pair0533 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair1111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533 pair1111 8 33 19 28 0 0 0 0 0 pair_query0533.permutations pair_query1111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0533 pair1111 533 1111 228 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0533 pair_query1111 holo_map228 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    19 28 33 198 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 19 33 34 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 28 8 34 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 19 8 198 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2239 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0533_1202 :
    rowColumnCheck integerGrams directData pair0533 1202 = true :=
  row_decoded_column integerGrams directData pair0533 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0533 pair1202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0533 pair1202 8 33 21 26 0 0 0 0 0 pair_query0533.permutations pair_query1202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0533 pair1202 533 1202 228 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0533 pair_query1202 holo_map228 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 26 33 2 1 5 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 26 21 33 230 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 26 8 230 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2232 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 21 8 2 1 33 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2237 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_0036 :
    rowColumnCheck integerGrams directData pair0534 36 = true :=
  row_decoded_column integerGrams directData pair0534 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0036 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair0036 8 34 0 36 0 0 0 0 0 pair_query0534.permutations pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair0036 534 36 96 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0
    36 34 68 1 10 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0436 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 0 34 36 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 36 8 36 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2278 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 0 8 68 1 26 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2314 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1040 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_0293 :
    rowColumnCheck integerGrams directData pair0534 293 = true :=
  row_decoded_column integerGrams directData pair0534 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0293 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0534 pair0293 8 34 4 35 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0534.permutations
    pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData pair0534 pair0293 534 293 96 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0534 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 35 34 64 1 20 26 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 4 34 32 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0571 ordered_query0302 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 35 8 32 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2282 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 35 4 8 64 1 36 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2313 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1470 (by decide +kernel) )) scalar030_02)

theorem coefficient_0534_0534 :
    rowColumnCheck integerGrams directData pair0534 534 = true :=
  row_decoded_column integerGrams directData pair0534 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0534 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0534 pair0534 8 34 8 34 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0534.permutations
    pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData pair0534 pair0534 534 534 96 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0534
    pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 34 34 0 0 8 34 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0570 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 34 8 34 96 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0570 ordered_query0570 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 34 8 96 2 19 19 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2286 ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 34 8 8 0 0 34 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2312 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2286 (by decide +kernel) )) scalar047_03)

theorem coefficient_0534_0756 :
    rowColumnCheck integerGrams directData pair0534 756 = true :=
  row_decoded_column integerGrams directData pair0534 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0756 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair0756 8 34 12 30 0 0 0 0 0 pair_query0534.permutations pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair0756 534 756 96 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    30 34 4 1 20 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 30 12 34 100 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 30 8 100 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2290 ordered_query2018 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 12 8 4 1 16 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308
    ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_0811 :
    rowColumnCheck integerGrams directData pair0534 811 = true :=
  row_decoded_column integerGrams directData pair0534 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0811 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair0811 8 34 13 31 0 0 0 0 0 pair_query0534.permutations pair_query0811.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair0811 534 811 96 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0811 holo_map096 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    31 34 12 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 31 13 34 108 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query0905 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 13 31 8 108 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2291 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 13 8 12 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2309 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_0865 :
    rowColumnCheck integerGrams directData pair0534 865 = true :=
  row_decoded_column integerGrams directData pair0534 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0865 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair0865 8 34 14 32 0 0 0 0 0 pair_query0534.permutations pair_query0865.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair0865 534 865 96 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0865 holo_map096 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    32 34 140 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 14 34 236 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 32 8 236 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2292 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 14 8 140 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2310 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_0918 :
    rowColumnCheck integerGrams directData pair0534 918 = true :=
  row_decoded_column integerGrams directData pair0534 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0918 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair0918 8 34 15 33 0 0 0 0 0 pair_query0534.permutations pair_query0918.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair0918 534 918 96 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query0918 holo_map096 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    33 34 132 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 15 34 228 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query1039 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 33 8 228 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2293 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 15 8 132 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2311 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_0965 :
    rowColumnCheck integerGrams directData pair0534 965 = true :=
  row_decoded_column integerGrams directData pair0534 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair0965 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0534 pair0965 8 34 16 29 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0534.permutations
    pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData pair0534 pair0965 534 965 96 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0534
    pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 29 34 70 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0552 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    29 16 34 38 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0565 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 29 8 38 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2294
    ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 16 8 70 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2307 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0534_1158 :
    rowColumnCheck integerGrams directData pair0534 1158 = true :=
  row_decoded_column integerGrams directData pair0534 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair1158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair1158 8 34 20 28 0 0 0 0 0 pair_query0534.permutations pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair1158 534 1158 96 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    20 28 34 66 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 20 34 34 1 5 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 28 8 34 1 34 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2298 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 20 8 66 2 27 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2306 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_1203 :
    rowColumnCheck integerGrams directData pair0534 1203 = true :=
  row_decoded_column integerGrams directData pair0534 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair1203 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair1203 8 34 21 27 0 0 0 0 0 pair_query0534.permutations pair_query1203.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair1203 534 1203 96 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query1203 holo_map096 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 27 34 2 1 5 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0224 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 21 34 98 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 27 8 98 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2299 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 21 8 2 1 34 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2305 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1375 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_1244 :
    rowColumnCheck integerGrams directData pair0534 1244 = true :=
  row_decoded_column integerGrams directData pair0534 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair1244 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534
    pair1244 8 34 22 23 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0534.permutations pair_query1244.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0534 pair1244 534 1244 96 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0534 pair_query1244
    holo_map096 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 23 34 6 2 8 20 28 1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0558 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 22 34 102 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0559 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 23 8 102 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2300 ordered_query1549 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 22 8 6 2 25 19 28 1 1 34242231940427512342629963675
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2301 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) )) scalar030_01)

theorem coefficient_0534_1981 :
    rowColumnCheck integerGrams directData pair0534 1981 = true :=
  row_decoded_column integerGrams directData pair0534 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair1981 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair1981 8 34 43 46 0 0 0 0 0 pair_query0534.permutations pair_query1981.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair1981 534 1981 96 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query1981 holo_map096 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    43 46 34 5 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query3116 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 43 34 101 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2915 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 43 46 8 101 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2321 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 46 43 8 5 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2324 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_2176 :
    rowColumnCheck integerGrams directData pair0534 2176 = true :=
  row_decoded_column integerGrams directData pair0534 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair2176 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair2176 8 34 53 56 0 0 0 0 0 pair_query0534.permutations pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair2176 534 2176 96 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    53 56 34 21 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query3786 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 53 34 117 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query3585 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 53 56 8 117 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2331 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 56 53 8 21 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2334 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0534_2271 :
    rowColumnCheck integerGrams directData pair0534 2271 = true :=
  row_decoded_column integerGrams directData pair0534 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0534 pair2271 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0534 pair2271 8 34 63 66 0 0 0 0 0 pair_query0534.permutations pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0534 pair2271 534 2271 96 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0534 pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    63 66 34 20 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query4456 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 63 34 116 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query4255 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 63 66 8 116 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2341 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 66 63 8 20 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2344 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_0030 :
    rowColumnCheck integerGrams directData pair0535 30 = true :=
  row_decoded_column integerGrams directData pair0535 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0535 pair0030 8 35 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0535.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair0535 pair0030 535 30 32 1 5 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0535
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 30 35 68 1 10 6 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    30 0 35 100 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0566 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 30 8 100 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 30 0 8 68 1 16 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2375 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0640 (by decide +kernel) )) scalar057_05)

theorem coefficient_0535_0097 :
    rowColumnCheck integerGrams directData pair0535 97 = true :=
  row_decoded_column integerGrams directData pair0535 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0097 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535
    pair0097 8 35 1 31 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0535.permutations pair_query0097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0535 pair0097 535 97 32 1 5 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0535 pair_query0097 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 31 35 76 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 31 1 35 108 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0567 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 1 31 8 108 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2346 ordered_query2085 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 1 8 76 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2376 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_0535_0163 :
    rowColumnCheck integerGrams directData pair0535 163 = true :=
  row_decoded_column integerGrams directData pair0535 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0163 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535
    pair0163 8 35 2 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0535.permutations pair_query0163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0535 pair0163 535 163 32 1 5 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0535 pair_query0163 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 32 35 204 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 32 2 35 236 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0568 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 2 32 8 236 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2347 ordered_query2152 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 2 8 204 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2377 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_0535_0228 :
    rowColumnCheck integerGrams directData pair0535 228 = true :=
  row_decoded_column integerGrams directData pair0535 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535
    pair0228 8 35 3 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0535.permutations pair_query0228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0535 pair0228 535 228 32 1 5 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0535 pair_query0228 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 33 35 196 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 33 3 35 228 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0569 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 3 33 8 228 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2348 ordered_query2219 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 3 8 196 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2378 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_0535_0292 :
    rowColumnCheck integerGrams directData pair0535 292 = true :=
  row_decoded_column integerGrams directData pair0535 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0292 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0535 pair0292 8 35 4 34 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0535.permutations
    pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData pair0535 pair0292 535 292 32 1 5 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0535
    pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 34 35 64 1 20 36 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0540 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 4 35 96 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0570 ordered_query0303
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 34 8 96 2 18 19 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2349 ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 4 8 64 1 26 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2379
    ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_0535_0535 :
    rowColumnCheck integerGrams directData pair0535 535 = true :=
  row_decoded_column integerGrams directData pair0535 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0535 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0535 pair0535 8 35 8 35 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0535.permutations
    pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData pair0535 pair0535 535 535 32 1 5 5 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0535
    pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 35 35 0 0 8 35 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0571 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 35 8 35 32 1 5 5 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0571 ordered_query0571 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 35 8 32 1 15 15 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2353 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0615 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 35 8 8 0 0 35 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2380 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2353 (by decide +kernel) )) scalar057_06)

theorem coefficient_0535_0762 :
    rowColumnCheck integerGrams directData pair0535 762 = true :=
  row_decoded_column integerGrams directData pair0535 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0762 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0535 pair0762 8 35 12 36 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0535.permutations
    pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData pair0535 pair0762 535 762 32 1 5 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0535
    pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 36 35 4 1 20 36 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 12 35 36 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0572 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 36 8 36 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2357 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 36 12 8 4 1 26 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2381 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_0535_0959 :
    rowColumnCheck integerGrams directData pair0535 959 = true :=
  row_decoded_column integerGrams directData pair0535 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair0959 8 35 16 23 0 0 0 0 0 pair_query0535.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair0959 535 959 32 1 5 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    16 23 35 70 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 23 16 35 102 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 23 8 102 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 16 8 70 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query1080 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1010 :
    rowColumnCheck integerGrams directData pair0535 1010 = true :=
  row_decoded_column integerGrams directData pair0535 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair1010 8 35 17 24 0 0 0 0 0 pair_query0535.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair1010 535 1010 32 1 5 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 24 35 78 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 24 17 35 110 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query1174 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 24 8 110 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2362 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 24 17 8 78 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2369 ordered_query1147 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1060 :
    rowColumnCheck integerGrams directData pair0535 1060 = true :=
  row_decoded_column integerGrams directData pair0535 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair1060 8 35 18 25 0 0 0 0 0 pair_query0535.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair1060 535 1060 32 1 5 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    18 25 35 206 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 25 18 35 238 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 25 8 238 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2363 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 18 8 206 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2370 ordered_query1214 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1109 :
    rowColumnCheck integerGrams directData pair0535 1109 = true :=
  row_decoded_column integerGrams directData pair0535 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair1109 8 35 19 26 0 0 0 0 0 pair_query0535.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair1109 535 1109 32 1 5 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    19 26 35 198 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 26 19 35 230 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 26 8 230 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2364 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 19 8 198 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2371 ordered_query1281 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1157 :
    rowColumnCheck integerGrams directData pair0535 1157 = true :=
  row_decoded_column integerGrams directData pair0535 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair1157 8 35 20 27 0 0 0 0 0 pair_query0535.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair1157 535 1157 32 1 5 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    20 27 35 66 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 20 35 98 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 27 8 98 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2365 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 20 8 66 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2372 ordered_query1348
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1204 :
    rowColumnCheck integerGrams directData pair0535 1204 = true :=
  row_decoded_column integerGrams directData pair0535 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair1204 8 35 21 28 0 0 0 0 0 pair_query0535.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair1204 535 1204 32 1 5 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 28 35 2 1 5 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0225 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 21 35 34 1 5 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 28 8 34 1 35 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2366 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 21 8 2 1 35 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1415 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1250 :
    rowColumnCheck integerGrams directData pair0535 1250 = true :=
  row_decoded_column integerGrams directData pair0535 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair1250 8 35 22 29 0 0 0 0 0 pair_query0535.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair1250 535 1250 32 1 5 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 29 35 6 2 8 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 22 35 38 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 29 8 38 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2367 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 22 8 6 2 26 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2374 ordered_query1482 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_1822 :
    rowColumnCheck integerGrams directData pair0535 1822 = true :=
  row_decoded_column integerGrams directData pair0535 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair1822 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535
    pair1822 8 35 37 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0535.permutations pair_query1822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0535 pair1822 535 1822 32 1 5 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0535 pair_query1822 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 46 35 69 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0573 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 46 37 35 101 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 37 46 8 101 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2382
    ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46 37 8 69 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2391 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0535_2003 :
    rowColumnCheck integerGrams directData pair0535 2003 = true :=
  row_decoded_column integerGrams directData pair0535 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair2003 8 35 44 45 0 0 0 0 0 pair_query0535.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair2003 535 2003 32 1 5 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    44 45 35 71 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 45 44 35 103 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44 45 8 103 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2389 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 44 8 71 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2390 ordered_query2956 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_2077 :
    rowColumnCheck integerGrams directData pair0535 2077 = true :=
  row_decoded_column integerGrams directData pair0535 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair2077 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535
    pair2077 8 35 47 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0535.permutations pair_query2077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0535 pair2077 535 2077 32 1 5 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0535 pair_query2077 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 56 35 85 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0583 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 56 47 35 117 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0592 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 47 56 8 117 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2392
    ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56 47 8 85 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2401 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0535_2188 :
    rowColumnCheck integerGrams directData pair0535 2188 = true :=
  row_decoded_column integerGrams directData pair0535 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair2188 8 35 54 55 0 0 0 0 0 pair_query0535.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair2188 535 2188 32 1 5 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    54 55 35 87 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 54 35 119 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 55 8 119 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2399 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 54 8 87 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2400 ordered_query3626 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0535_2232 :
    rowColumnCheck integerGrams directData pair0535 2232 = true :=
  row_decoded_column integerGrams directData pair0535 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair2232 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535
    pair2232 8 35 57 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0535.permutations pair_query2232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0535 pair2232 535 2232 32 1 5 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0535 pair_query2232 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 66 35 84 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0593 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 66
    57 35 116 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0602 ordered_query3854 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 57 66 8 116 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2402 ordered_query4430 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 66
    57 8 84 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2411 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0535_2273 :
    rowColumnCheck integerGrams directData pair0535 2273 = true :=
  row_decoded_column integerGrams directData pair0535 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0535 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0535 pair2273 8 35 64 65 0 0 0 0 0 pair_query0535.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0535 pair2273 535 2273 32 1 5 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0535 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    64 65 35 86 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 64 35 118 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query4323 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 64 65 8 118 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2409 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 65 64 8 86 3 6 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2410 ordered_query4296 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_0034 :
    rowColumnCheck integerGrams directData pair0536 34 = true :=
  row_decoded_column integerGrams directData pair0536 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0034 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair0034 8 36 0 34 0 0 0 0 0 pair_query0536.permutations pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair0034 536 34 36 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 34
    36 68 1 10 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 0 36 96 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 34 8 96 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2412 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 0 8 68 1 36 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2446 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_0288 :
    rowColumnCheck integerGrams directData pair0536 288 = true :=
  row_decoded_column integerGrams directData pair0536 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0288 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair0288 8 36 4 30 0 0 0 0 0 pair_query0536.permutations pair_query0288.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair0288 536 288 36 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0288 holo_map036 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 30
    36 64 1 20 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 30 4 36 100 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 30 8 100 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2416 ordered_query2018 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 4 8 64 1 16 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2442 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_0351 :
    rowColumnCheck integerGrams directData pair0536 351 = true :=
  row_decoded_column integerGrams directData pair0536 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0351 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair0351 8 36 5 31 0 0 0 0 0 pair_query0536.permutations pair_query0351.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair0351 536 351 36 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0351 holo_map036 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 31
    36 72 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 31 5 36 108 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query0371 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 5 31 8 108 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2417 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 5 8 72 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2443 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_0413 :
    rowColumnCheck integerGrams directData pair0536 413 = true :=
  row_decoded_column integerGrams directData pair0536 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0413 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair0413 8 36 6 32 0 0 0 0 0 pair_query0536.permutations pair_query0413.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair0413 536 413 36 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0413 holo_map036 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 32
    36 200 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 6 36 236 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query0438 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 32 8 236 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2418 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 6 8 200 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2444 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_0474 :
    rowColumnCheck integerGrams directData pair0536 474 = true :=
  row_decoded_column integerGrams directData pair0536 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0474 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0536 pair0474 8 36 7 33 0 0 0 0 0 pair_query0536.permutations pair_query0474.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0536 pair0474 536 474 36 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0536 pair_query0474 holo_map036 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 33
    36 192 2 20 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 7 36 228 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query0505 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 33 8 228 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2419 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 7 8 192 2 13 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2445 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )) scalar065_10)

theorem coefficient_0536_0536 :
    rowColumnCheck integerGrams directData pair0536 536 = true :=
  row_decoded_column integerGrams directData pair0536 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0536 pair0536 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0536 pair0536 8 36 8 36 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0536.permutations
    pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData pair0536 pair0536 536 536 36 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0536
    pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 36 36 0 0 8 36 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0572 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 36 8 36 36 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0572 ordered_query0572 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 36 8 36 2 19 19 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2420 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 36 8 8 0 0 36 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2448 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2420 (by decide +kernel) )) scalar047_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
