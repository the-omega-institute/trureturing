/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch005.coefficient_0154_1019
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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

theorem coefficient_0154_1019 :
    rowColumnCheck integerGrams directData pair0154 1019 = true :=
  row_decoded_column integerGrams directData pair0154 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1019 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0154 pair1019 2 23 17 33 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0154.permutations
    pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair1019 154 1019 170 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17 33 23 130 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0151 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 17 23 40 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0167 ordered_query1162 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 17 33 2 40 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1558 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 33 17 2 130 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1574 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0154_1065 :
    rowColumnCheck integerGrams directData pair0154 1065 = true :=
  row_decoded_column integerGrams directData pair0154 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0154 pair1065 2 23 18 30 0 0 0 0 0 pair_query0154.permutations pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0154 pair1065 154 1065 170 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0154 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 30 23 2 1 2 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2033 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 30 18 23 168 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0164 ordered_query1229 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 18 30 2 168 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1559 ordered_query2012
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 30 18 2 2 1 20 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1571 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )) scalar065_10)

theorem coefficient_0154_1114 :
    rowColumnCheck integerGrams directData pair0154 1114 = true :=
  row_decoded_column integerGrams directData pair0154 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1114 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0154
    pair1114 2 23 19 31 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0154.permutations pair_query1114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0154 pair1114 154 1114 170 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0154 pair_query1114 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 19 31 23 10 2 8 25 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0153 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31 19 23 160 2 8 25 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19 31 2 160 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1560
    ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 31 19 2 10 2 20 19 28
    1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1572 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0154_1878 :
    rowColumnCheck integerGrams directData pair0154 1878 = true :=
  row_decoded_column integerGrams directData pair0154 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1878 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0154 pair1878 2 23 39 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0154.permutations
    pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair1878 154 1878 170 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 45 23 1 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0173 ordered_query3038 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 45 39 23 171 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0179 ordered_query2636 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 39 45 2 171 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1580 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    45 39 2 1 1 8 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1586 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0332 (by decide +kernel) )) scalar063_03)

theorem coefficient_0154_2113 :
    rowColumnCheck integerGrams directData pair0154 2113 = true :=
  row_decoded_column integerGrams directData pair0154 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair2113 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0154 pair2113 2 23 49 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0154.permutations
    pair_query2113.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair2113 154 2113 170 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query2113 holo_map170 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 55 23 17 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0183 ordered_query3708 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 55 49 23 187 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0189 ordered_query3306 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 49 55 2 187 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1590 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    55 49 2 17 1 8 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1596 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0332 (by decide +kernel) )) scalar063_03)

theorem coefficient_0154_2248 :
    rowColumnCheck integerGrams directData pair0154 2248 = true :=
  row_decoded_column integerGrams directData pair0154 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair2248 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0154 pair2248 2 23 59 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0154.permutations
    pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair2248 154 2248 170 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 65 23 16 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0193 ordered_query4378 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 65 59 23 186 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0199 ordered_query3976 First066Data.first066_mixed_map186
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 59 65 2 186 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1600 ordered_query4357 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 23 65 59 2 16 1 8 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1606 ordered_query3955 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332 (by decide +kernel) )) scalar063_03)

theorem coefficient_0155_0026 :
    rowColumnCheck integerGrams directData pair0155 26 = true :=
  row_decoded_column integerGrams directData pair0155 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair0026 2 24 0 26 0 0 0 0 0 pair_query0155.permutations pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair0026 155 26 162 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    26 24 136 1 10 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0435 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 0 24 42 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query0024 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 0 26 2 42 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1608 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 0 2 136 1 25 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1000 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_0091 :
    rowColumnCheck integerGrams directData pair0155 91 = true :=
  row_decoded_column integerGrams directData pair0155 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0091 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0155 pair0091 2 24 1 25 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0155.permutations
    pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData pair0155 pair0091 155 91 162 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0155 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 25 24 128 1 20 25 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 1 24 34 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0159 ordered_query0091 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 25 2 34 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1609 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 25 1 2 128 1 35 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1633 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1430 (by decide +kernel) )) scalar030_02)

theorem coefficient_0155_0155 :
    rowColumnCheck integerGrams directData pair0155 155 = true :=
  row_decoded_column integerGrams directData pair0155 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0155 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0155 pair0155 2 24 2 24 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0155.permutations
    pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData pair0155 pair0155 155 155 162 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0155
    pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 24 24 0 0 2 24 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0158 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 24 2 24 162 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0158 ordered_query0158 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 2 24 2 162 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1610 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    24 2 2 0 0 24 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1632 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1610 (by decide +kernel) )) scalar047_03)

theorem coefficient_0155_0218 :
    rowColumnCheck integerGrams directData pair0155 218 = true :=
  row_decoded_column integerGrams directData pair0155 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0218 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair0218 2 24 3 23 0 0 0 0 0 pair_query0155.permutations pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair0218 155 218 162 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    23 24 8 1 20 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 23 3 24 170 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0157 ordered_query0225 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 3 23 2 170 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1611 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 3 2 8 1 15 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_0468 :
    rowColumnCheck integerGrams directData pair0155 468 = true :=
  row_decoded_column integerGrams directData pair0155 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0468 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair0468 2 24 7 27 0 0 0 0 0 pair_query0155.permutations pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair0468 155 468 162 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    27 24 12 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 27 7 24 174 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0004
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 27 2 174 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1615 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 7 2 12 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_0699 :
    rowColumnCheck integerGrams directData pair0155 699 = true :=
  row_decoded_column integerGrams directData pair0155 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0699 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair0699 2 24 11 28 0 0 0 0 0 pair_query0155.permutations pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair0699 155 699 162 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 28 24 76 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 11 24 238 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 28 2 238 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1619 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 11 2 76 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_0914 :
    rowColumnCheck integerGrams directData pair0155 914 = true :=
  row_decoded_column integerGrams directData pair0155 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0914 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair0914 2 24 15 29 0 0 0 0 0 pair_query0155.permutations pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair0914 155 914 162 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 29 24 72 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 15 24 234 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1029 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 15 29 2 234 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1623 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 15 2 72 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_0969 :
    rowColumnCheck integerGrams directData pair0155 969 = true :=
  row_decoded_column integerGrams directData pair0155 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0969 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155
    pair0969 2 24 16 33 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0155.permutations pair_query0969.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0155 pair0969 155 969 162 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0969
    holo_map162 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 33 24 138 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0150 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 16 24 40 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0167 ordered_query1096 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 16 33 2 40 2 21 19 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query1624 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 33 16 2 138 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1641 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_0155_1018 :
    rowColumnCheck integerGrams directData pair0155 1018 = true :=
  row_decoded_column integerGrams directData pair0155 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1018 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair1018 2 24 17 32 0 0 0 0 0 pair_query0155.permutations pair_query1018.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair1018 155 1018 162 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1018 holo_map162 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 32 24 130 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 17 24 32 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 32 2 32 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1625 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 32 17 2 130 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1640 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_1066 :
    rowColumnCheck integerGrams directData pair0155 1066 = true :=
  row_decoded_column integerGrams directData pair0155 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1066 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair1066 2 24 18 31 0 0 0 0 0 pair_query0155.permutations pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair1066 155 1066 162 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 31 24 2 1 2 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 31 18 24 160 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1230 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 18 31 2 160 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1626 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 18 2 2 1 21 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1639 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_1113 :
    rowColumnCheck integerGrams directData pair0155 1113 = true :=
  row_decoded_column integerGrams directData pair0155 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1113 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0155 pair1113 2 24 19 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0155.permutations
    pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData pair0155 pair1113 155 1113 162 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0155
    pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 19 30 24 10 2 8 24 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0153 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    30 19 24 168 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0164 ordered_query1297 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 19 30 2 168 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1627 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 30 19 2 10 2 21 19 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1638 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0155_1905 :
    rowColumnCheck integerGrams directData pair0155 1905 = true :=
  row_decoded_column integerGrams directData pair0155 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1905 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair1905 2 24 40 45 0 0 0 0 0 pair_query0155.permutations pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair1905 155 1905 162 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 45 24 9 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query3039 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 40 24 171 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query2704 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 40 45 2 171 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1648 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 45 40 2 9 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1653 ordered_query2682 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_2130 :
    rowColumnCheck integerGrams directData pair0155 2130 = true :=
  row_decoded_column integerGrams directData pair0155 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair2130 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair2130 2 24 50 55 0 0 0 0 0 pair_query0155.permutations pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair2130 155 2130 162 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 55 24 25 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3709 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 50 24 187 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3374 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 50 55 2 187 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1658 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 55 50 2 25 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1663 ordered_query3352 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0155_2255 :
    rowColumnCheck integerGrams directData pair0155 2255 = true :=
  row_decoded_column integerGrams directData pair0155 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair2255 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0155 pair2255 2 24 60 65 0 0 0 0 0 pair_query0155.permutations pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0155 pair2255 155 2255 162 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0155 pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 65 24 24 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query4379 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 60 24 186 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query4044 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 60 65 2 186 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1668 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 65 60 2 24 2 6 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1673 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_0023 :
    rowColumnCheck integerGrams directData pair0156 23 = true :=
  row_decoded_column integerGrams directData pair0156 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0156 pair0023 2 25 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0156.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair0156 pair0023 156 23 34 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0156
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 23 25 136 1 10 5 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    23 0 25 170 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0157 ordered_query0025 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 0 23 2 170 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1675
    ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 0 2 136 1 15 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1698 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0600
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0156_0090 :
    rowColumnCheck integerGrams directData pair0156 90 = true :=
  row_decoded_column integerGrams directData pair0156 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0090 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0156 pair0090 2 25 1 24 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0156.permutations
    pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData pair0156 pair0090 156 90 34 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0156
    pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 24 25 128 1 20 35 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 24 1 25 162 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0158 ordered_query0092 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 1 24 2 162 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1676 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 24 1 2 128 1 25 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1699 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030 (by decide +kernel) )) scalar057_01)

theorem coefficient_0156_0156 :
    rowColumnCheck integerGrams directData pair0156 156 = true :=
  row_decoded_column integerGrams directData pair0156 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0156 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0156 pair0156 2 25 2 25 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0156.permutations
    pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData pair0156 pair0156 156 156 34 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0156
    pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 25 25 0 0 2 25 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0159 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 25 2 25 34 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0159 ordered_query0159 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 25 2 34 1 12 12 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1677 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 25 2 2 0 0 25 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1700 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1677 (by decide +kernel) )) scalar057_06)

theorem coefficient_0156_0221 :
    rowColumnCheck integerGrams directData pair0156 221 = true :=
  row_decoded_column integerGrams directData pair0156 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0221 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0156 pair0221 2 25 3 26 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0156.permutations
    pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData pair0156 pair0221 156 221 34 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0156
    pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 26 25 8 1 20 35 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 3 25 42 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0160 ordered_query0226 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 3 26 2 42 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1678
    ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 3 2 8 1 25 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1701 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0156_0285 :
    rowColumnCheck integerGrams directData pair0156 285 = true :=
  row_decoded_column integerGrams directData pair0156 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0285 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156
    pair0285 2 25 4 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0156.permutations pair_query0285.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0156 pair0285 156 285 34 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0285 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 27 25 140 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 27 4 25 174 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0161 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 4 27 2 174 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1679 ordered_query1811 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 4 2 140 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0156_0528 :
    rowColumnCheck integerGrams directData pair0156 528 = true :=
  row_decoded_column integerGrams directData pair0156 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0528 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156
    pair0528 2 25 8 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0156.permutations pair_query0528.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0156 pair0528 156 528 34 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0528 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 28 25 204 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 28 8 25 238 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0162 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 8 28 2 238 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1683 ordered_query1878 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 8 2 204 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0156_0755 :
    rowColumnCheck integerGrams directData pair0156 755 = true :=
  row_decoded_column integerGrams directData pair0156 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0755 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156
    pair0755 2 25 12 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0156.permutations pair_query0755.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0156 pair0755 156 755 34 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0755 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 29 25 200 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 29 12 25 234 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0163 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 12 29 2 234 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1687 ordered_query1945 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 12 2 200 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0156_0966 :
    rowColumnCheck integerGrams directData pair0156 966 = true :=
  row_decoded_column integerGrams directData pair0156 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair0966 2 25 16 30 0 0 0 0 0 pair_query0156.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair0966 156 966 34 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    16 30 25 138 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0150 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 30 16 25 168 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0164 ordered_query1097 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 30 2 168 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1691 ordered_query2012
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 16 2 138 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1705 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1017 :
    rowColumnCheck integerGrams directData pair0156 1017 = true :=
  row_decoded_column integerGrams directData pair0156 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair1017 2 25 17 31 0 0 0 0 0 pair_query0156.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair1017 156 1017 34 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 31 25 130 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 31 17 25 160 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 31 2 160 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1692 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 17 2 130 2 22 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1706 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1067 :
    rowColumnCheck integerGrams directData pair0156 1067 = true :=
  row_decoded_column integerGrams directData pair0156 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair1067 2 25 18 32 0 0 0 0 0 pair_query0156.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair1067 156 1067 34 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 32 25 2 1 2 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 18 25 32 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 32 2 32 1 22 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1693 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 18 2 2 1 22 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1707 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1116 :
    rowColumnCheck integerGrams directData pair0156 1116 = true :=
  row_decoded_column integerGrams directData pair0156 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair1116 2 25 19 33 0 0 0 0 0 pair_query0156.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair1116 156 1116 34 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 33 25 10 2 8 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 19 25 40 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query1298 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 19 33 2 40 2 22 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1694 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 33 19 2 10 2 22 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1708 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1164 :
    rowColumnCheck integerGrams directData pair0156 1164 = true :=
  row_decoded_column integerGrams directData pair0156 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair1164 2 25 20 34 0 0 0 0 0 pair_query0156.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair1164 156 1164 34 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 34 25 142 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 20 25 172 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 34 2 172 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1695 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 20 2 142 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1709 ordered_query1342 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1211 :
    rowColumnCheck integerGrams directData pair0156 1211 = true :=
  row_decoded_column integerGrams directData pair0156 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair1211 2 25 21 35 0 0 0 0 0 pair_query0156.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair1211 156 1211 34 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    21 35 25 206 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 21 25 236 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 35 2 236 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1696 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 21 2 206 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1710 ordered_query1409 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1257 :
    rowColumnCheck integerGrams directData pair0156 1257 = true :=
  row_decoded_column integerGrams directData pair0156 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair1257 2 25 22 36 0 0 0 0 0 pair_query0156.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair1257 156 1257 34 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    22 36 25 202 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 22 25 232 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 36 2 232 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1697 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 22 2 202 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1711 ordered_query1476 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_1821 :
    rowColumnCheck integerGrams directData pair0156 1821 = true :=
  row_decoded_column integerGrams directData pair0156 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1821 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156
    pair1821 2 25 37 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0156.permutations pair_query1821.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0156 pair1821 156 1821 34 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1821 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 45 25 137 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query3040 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 45 37 25 171 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0179 ordered_query2504 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 37 45 2 171 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1712 ordered_query3017 mixed_map171
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 45 37 2 137 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1720 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0156_2004 :
    rowColumnCheck integerGrams directData pair0156 2004 = true :=
  row_decoded_column integerGrams directData pair0156 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair2004 2 25 44 46 0 0 0 0 0 pair_query0156.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair2004 156 2004 34 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    44 46 25 139 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query3107 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 44 25 169 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2973 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 44 46 2 169 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1719 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 46 44 2 139 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1721 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_2076 :
    rowColumnCheck integerGrams directData pair0156 2076 = true :=
  row_decoded_column integerGrams directData pair0156 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2076 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156
    pair2076 2 25 47 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0156.permutations pair_query2076.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0156 pair2076 156 2076 34 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2076 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 55 25 153 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3710 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 55 47 25 187 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3174 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 47 55 2 187 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1722 ordered_query3687 mixed_map187
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 55 47 2 153 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1730 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0156_2189 :
    rowColumnCheck integerGrams directData pair0156 2189 = true :=
  row_decoded_column integerGrams directData pair0156 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair2189 2 25 54 56 0 0 0 0 0 pair_query0156.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair2189 156 2189 34 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    54 56 25 155 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3777 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 54 25 185 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3643 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 54 56 2 185 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1729 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 56 54 2 155 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1731 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0156_2231 :
    rowColumnCheck integerGrams directData pair0156 2231 = true :=
  row_decoded_column integerGrams directData pair0156 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2231 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156
    pair2231 2 25 57 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0156.permutations pair_query2231.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0156 pair2231 156 2231 34 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2231 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 65 25 152 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0191 ordered_query4380 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 65
    57 25 186 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0199 ordered_query3844 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 57 65 2 186 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1732 ordered_query4357 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 65
    57 2 152 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1740 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0156_2274 :
    rowColumnCheck integerGrams directData pair0156 2274 = true :=
  row_decoded_column integerGrams directData pair0156 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0156 pair2274 2 25 64 66 0 0 0 0 0 pair_query0156.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0156 pair2274 156 2274 34 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    64 66 25 154 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query4447 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 64 25 184 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query4313 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 64 66 2 184 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1739 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 66 64 2 154 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1741 ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_0024 :
    rowColumnCheck integerGrams directData pair0157 24 = true :=
  row_decoded_column integerGrams directData pair0157 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0024 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair0024 2 26 0 24 0 0 0 0 0 pair_query0157.permutations pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair0024 157 24 42 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 24
    26 136 1 10 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0425 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 24 0 26 162 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 24 2 162 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1742 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 0 2 136 1 35 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_0089 :
    rowColumnCheck integerGrams directData pair0157 89 = true :=
  row_decoded_column integerGrams directData pair0157 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair0089 2 26 1 23 0 0 0 0 0 pair_query0157.permutations pair_query0089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair0089 157 89 42 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0089 holo_map042 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 23
    26 128 1 20 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 23 1 26 170 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0157 ordered_query0093 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 23 2 170 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1743 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 1 2 128 1 15 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_0157 :
    rowColumnCheck integerGrams directData pair0157 157 = true :=
  row_decoded_column integerGrams directData pair0157 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0157 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0157 pair0157 2 26 2 26 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0157.permutations
    pair_query0157.permutations (row_hnum_of_cached_queries integerGrams directData pair0157 pair0157 157 157 42 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0157
    pair_query0157 holo_map042 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 26 26 0 0 2 26 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0160 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 26 2 26 42 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0160 ordered_query0160 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 2 26 2 42 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1744 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    26 2 2 0 0 26 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1768 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1744 (by decide +kernel) )) scalar047_03)

theorem coefficient_0157_0220 :
    rowColumnCheck integerGrams directData pair0157 220 = true :=
  row_decoded_column integerGrams directData pair0157 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0220 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0157 pair0220 2 26 3 25 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0157.permutations
    pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData pair0157 pair0220 157 220 42 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0157
    pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 25 26 8 1 20 25 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    25 3 26 34 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0159 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 25 2 34 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1745 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 25 3 2 8 1 35 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1767 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1430 (by decide +kernel) )) scalar030_02)

theorem coefficient_0157_0347 :
    rowColumnCheck integerGrams directData pair0157 347 = true :=
  row_decoded_column integerGrams directData pair0157 pair0347 347 pair_query0347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0347 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair0347 2 26 5 27 0 0 0 0 0 pair_query0157.permutations pair_query0347.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair0347 157 347 42 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0347 holo_map042 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 27
    26 132 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 5 26 174 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 27 2 174 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1747 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 5 2 132 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_0586 :
    rowColumnCheck integerGrams directData pair0157 586 = true :=
  row_decoded_column integerGrams directData pair0157 pair0586 586 pair_query0586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0586 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair0586 2 26 9 28 0 0 0 0 0 pair_query0157.permutations pair_query0586.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair0586 157 586 42 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0586 holo_map042 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 28
    26 196 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 9 26 238 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 28 2 238 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1751 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 9 2 196 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_0809 :
    rowColumnCheck integerGrams directData pair0157 809 = true :=
  row_decoded_column integerGrams directData pair0157 pair0809 809 pair_query0809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0809 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair0809 2 26 13 29 0 0 0 0 0 pair_query0157.permutations pair_query0809.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair0809 157 809 42 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0809 holo_map042 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 29
    26 192 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 13 26 234 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 29 2 234 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1755 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 13 2 192 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0873 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_0967 :
    rowColumnCheck integerGrams directData pair0157 967 = true :=
  row_decoded_column integerGrams directData pair0157 pair0967 967 pair_query0967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0967 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0157 pair0967 2 26 16 31 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0157.permutations
    pair_query0967.permutations (row_hnum_of_cached_queries integerGrams directData pair0157 pair0967 157 967 42 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0157
    pair_query0967 holo_map042 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 31 26 138 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0150 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    31 16 26 160 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0165 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 31 2 160 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1758 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 31 16 2 138 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1773 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0157_1016 :
    rowColumnCheck integerGrams directData pair0157 1016 = true :=
  row_decoded_column integerGrams directData pair0157 pair1016 1016 pair_query1016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1016 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157
    pair1016 2 26 17 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0157.permutations pair_query1016.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0157 pair1016 157 1016 42 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1016 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17 30 26 130 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0151 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 17 26 168 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0164 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 30 2 168 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1759
    ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 17 2 130 2 21 19
    28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1772 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0157_1068 :
    rowColumnCheck integerGrams directData pair0157 1068 = true :=
  row_decoded_column integerGrams directData pair0157 pair1068 1068 pair_query1068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair1068 2 26 18 33 0 0 0 0 0 pair_query0157.permutations pair_query1068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair1068 157 1068 42 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1068 holo_map042 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 33 26 2 1 2 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 18 26 40 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 33 2 40 2 23 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1760 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 18 2 2 1 23 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1775 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_1115 :
    rowColumnCheck integerGrams directData pair0157 1115 = true :=
  row_decoded_column integerGrams directData pair0157 pair1115 1115 pair_query1115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair1115 2 26 19 32 0 0 0 0 0 pair_query0157.permutations pair_query1115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair1115 157 1115 42 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1115 holo_map042 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 32 26 10 2 8 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 19 26 32 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 32 2 32 1 23 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1761 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 19 2 10 2 23 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1774 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_1850 :
    rowColumnCheck integerGrams directData pair0157 1850 = true :=
  row_decoded_column integerGrams directData pair0157 pair1850 1850 pair_query1850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1850 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair1850 2 26 38 45 0 0 0 0 0 pair_query0157.permutations pair_query1850.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair1850 157 1850 42 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1850 holo_map042 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38
    45 26 129 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query3041 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 38 26 171 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query2572 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 38 45 2 171 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1780 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 45 38 2 129 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1787 ordered_query2548 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_2095 :
    rowColumnCheck integerGrams directData pair0157 2095 = true :=
  row_decoded_column integerGrams directData pair0157 pair2095 2095 pair_query2095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair2095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair2095 2 26 48 55 0 0 0 0 0 pair_query0157.permutations pair_query2095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair2095 157 2095 42 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query2095 holo_map042 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    55 26 145 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3711 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 48 26 187 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3242 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 48 55 2 187 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1790 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 55 48 2 145 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1797 ordered_query3218 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0157_2240 :
    rowColumnCheck integerGrams directData pair0157 2240 = true :=
  row_decoded_column integerGrams directData pair0157 pair2240 2240 pair_query2240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair2240 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0157 pair2240 2 26 58 65 0 0 0 0 0 pair_query0157.permutations pair_query2240.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0157 pair2240 157 2240 42 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0157 pair_query2240 holo_map042 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58
    65 26 144 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query4381 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 58 26 186 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query3912 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 58 65 2 186 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1800 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 65 58 2 144 2 6 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1807 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0158_0158 :
    rowColumnCheck integerGrams directData pair0158 158 = true :=
  row_decoded_column integerGrams directData pair0158 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0158 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0158 pair0158 2 27 2 27 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0158.permutations
    pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData pair0158 pair0158 158 158 174 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0158
    pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 27 27 0 0 2 27 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0161 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 27 2 27 174 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0161 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 27 2 174 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1811 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    27 2 2 0 0 27 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1836 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1811 (by decide +kernel) )) scalar030_06)

theorem coefficient_0158_0283 :
    rowColumnCheck integerGrams directData pair0158 283 = true :=
  row_decoded_column integerGrams directData pair0158 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0283 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158
    pair0283 2 27 4 25 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0158.permutations pair_query0283.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0158 pair0283 158 283 174 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0283 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 25 27 140 2 1 3 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 4 27 34 1 2 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0159 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 25 2 34 1 14 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1813
    ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 4 2 140 2 12 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0158_0346 :
    rowColumnCheck integerGrams directData pair0158 346 = true :=
  row_decoded_column integerGrams directData pair0158 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0346 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158 pair0346 2 27 5 26 0 0 0 0 0 pair_query0158.permutations pair_query0346.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0158 pair0346 158 346 174 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0346 holo_map174 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    26 27 132 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 5 27 42 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 26 2 42 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1814 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 5 2 132 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_0158_0404 :
    rowColumnCheck integerGrams directData pair0158 404 = true :=
  row_decoded_column integerGrams directData pair0158 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0404 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158
    pair0404 2 27 6 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0158.permutations pair_query0404.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0158 pair0404 158 404 174 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0404 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 23 27 4 1 2 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0140
    ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 6 27 170 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0157 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 6 23 2 170 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1815 ordered_query1543 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 6 2 4 1 15 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1832 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) )) scalar030_03)

theorem coefficient_0158_0465 :
    rowColumnCheck integerGrams directData pair0158 465 = true :=
  row_decoded_column integerGrams directData pair0158 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158 pair0465 2 27 7 24 0 0 0 0 0 pair_query0158.permutations pair_query0465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0158 pair0465 158 465 174 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0465 holo_map174 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    24 27 12 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 24 7 27 162 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 24 2 162 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1816 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 7 2 12 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_0158_0644 :
    rowColumnCheck integerGrams directData pair0158 644 = true :=
  row_decoded_column integerGrams directData pair0158 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0644 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158 pair0644 2 27 10 29 0 0 0 0 0 pair_query0158.permutations pair_query0644.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0158 pair0644 158 644 174 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0644 holo_map174 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 29
    27 68 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 29 10 27 234 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 29 2 234 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1819 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 10 2 68 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0158_0861 :
    rowColumnCheck integerGrams directData pair0158 861 = true :=
  row_decoded_column integerGrams directData pair0158 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0861 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158 pair0861 2 27 14 28 0 0 0 0 0 pair_query0158.permutations pair_query0861.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0158 pair0861 158 861 174 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0861 holo_map174 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 28
    27 64 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 28 14 27 238 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 28 2 238 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1823 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 14 2 64 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0158_1069 :
    rowColumnCheck integerGrams directData pair0158 1069 = true :=
  row_decoded_column integerGrams directData pair0158 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair1069 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158 pair1069 2 27 18 34 0 0 0 0 0 pair_query0158.permutations pair_query1069.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0158 pair1069 158 1069 174 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0158 pair_query1069 holo_map174 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 34 27 2 1 2 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 18 27 172 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 34 2 172 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1827 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 18 2 2 1 24 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0158_1162 :
    rowColumnCheck integerGrams directData pair0158 1162 = true :=
  row_decoded_column integerGrams directData pair0158 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair1162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0158 pair1162 2 27 20 32 0 0 0 0 0 pair_query0158.permutations pair_query1162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0158 pair1162 158 1162 174 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0158 pair_query1162 holo_map174 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 32 27 142 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 20 27 32 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 32 2 32 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 20 2 142 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1841 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0159_0159 :
    rowColumnCheck integerGrams directData pair0159 159 = true :=
  row_decoded_column integerGrams directData pair0159 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0159 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0159 pair0159 2 28 2 28 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0159.permutations
    pair_query0159.permutations (row_hnum_of_cached_queries integerGrams directData pair0159 pair0159 159 159 238 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0159
    pair_query0159 holo_map238 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 28 28 0 0 2 28 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0162 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 28 2 28 238 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0162 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 28 2 238 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1878 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    28 2 2 0 0 28 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1904 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1878 (by decide +kernel) )) scalar030_06)

theorem coefficient_0159_0410 :
    rowColumnCheck integerGrams directData pair0159 410 = true :=
  row_decoded_column integerGrams directData pair0159 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0410 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159 pair0410 2 28 6 29 0 0 0 0 0 pair_query0159.permutations pair_query0410.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0159 pair0410 159 410 238 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0410 holo_map238 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    29 28 4 1 2 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 29 6 28 234 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 29 2 234 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1882 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 6 2 4 1 25 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0159_0525 :
    rowColumnCheck integerGrams directData pair0159 525 = true :=
  row_decoded_column integerGrams directData pair0159 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0525 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159
    pair0525 2 28 8 25 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0159.permutations pair_query0525.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0159 pair0525 159 525 238 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0525 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 25 28 204 2 1 3 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 8 28 34 1 2 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0159 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 25 2 34 1 15 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1884
    ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 8 2 204 2 12 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0159_0584 :
    rowColumnCheck integerGrams directData pair0159 584 = true :=
  row_decoded_column integerGrams directData pair0159 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0584 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159 pair0584 2 28 9 26 0 0 0 0 0 pair_query0159.permutations pair_query0584.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0159 pair0584 159 584 238 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0584 holo_map238 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9
    26 28 196 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 9 28 42 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 26 2 42 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1885 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 9 2 196 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_0159_0638 :
    rowColumnCheck integerGrams directData pair0159 638 = true :=
  row_decoded_column integerGrams directData pair0159 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0638 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159
    pair0638 2 28 10 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0159.permutations pair_query0638.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0159 pair0638 159 638 238 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0638 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 23 28 68 1 2 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0144 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 10 28 170 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0157 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 10 23 2 170 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1886 ordered_query1543 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 10 2 68 1 15 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1899 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) )) scalar030_03)

theorem coefficient_0159_0695 :
    rowColumnCheck integerGrams directData pair0159 695 = true :=
  row_decoded_column integerGrams directData pair0159 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0695 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159 pair0695 2 28 11 24 0 0 0 0 0 pair_query0159.permutations pair_query0695.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0159 pair0695 159 695 238 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0695 holo_map238 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    24 28 76 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 24 11 28 162 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 24 2 162 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1887 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 11 2 76 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_0159_0860 :
    rowColumnCheck integerGrams directData pair0159 860 = true :=
  row_decoded_column integerGrams directData pair0159 pair0860 860 pair_query0860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0860 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159 pair0860 2 28 14 27 0 0 0 0 0 pair_query0159.permutations pair_query0860.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0159 pair0860 159 860 238 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0860 holo_map238 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14
    27 28 64 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 14 28 174 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 27 2 174 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1890 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 14 2 64 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
