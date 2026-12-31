/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch001.coefficient_0135_0073
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0135_0073 :
    rowColumnCheck integerGrams directData pair0135 73 = true :=
  row_decoded_column integerGrams directData pair0135 pair0073 73 pair_query0073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0135 pair0073 2 4 1 7 0 0 0 0 0 pair_query0135.permutations pair_query0073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0135 pair0073 135 73 140 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0073 holo_map140 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    7 4 128 1 20 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0811 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 7 1 4 12 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 7 2 12 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 1 2 128 1 1 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0070 (by decide +kernel) )) scalar065_10)

theorem coefficient_0135_0135 :
    rowColumnCheck integerGrams directData pair0135 135 = true :=
  row_decoded_column integerGrams directData pair0135 pair0135 135 pair_query0135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0135 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0135
    pair0135 2 4 2 4 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0135.permutations pair_query0135.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0135 pair0135 135 135 140 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0135 holo_map140 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 4 4 0 0 2 4 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 2 4 140 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 4 2 140 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0270 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 2 2 0 0 4 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0270 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0135_0200 :
    rowColumnCheck integerGrams directData pair0135 200 = true :=
  row_decoded_column integerGrams directData pair0135 pair0200 200 pair_query0200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0200 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0135 pair0200 2 4 3 5 0 0 0 0 0 pair_query0135.permutations pair_query0200.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0135 pair0200 135 200 140 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0200 holo_map140 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    5 4 8 1 20 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0811 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 5 3 4 132 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 3 5 2 132 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0271 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 3 2 8 1 1 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0070 (by decide +kernel) )) scalar065_10)

theorem coefficient_0135_0514 :
    rowColumnCheck integerGrams directData pair0135 514 = true :=
  row_decoded_column integerGrams directData pair0135 pair0514 514 pair_query0514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0514 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0135 pair0514 2 4 8 14 0 0 0 0 0 pair_query0135.permutations pair_query0514.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0135 pair0514 135 514 140 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0514 holo_map140 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8
    14 4 204 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 14 8 4 64 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 14 2 64 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 8 2 204 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0538 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0135_0573 :
    rowColumnCheck integerGrams directData pair0135 573 = true :=
  row_decoded_column integerGrams directData pair0135 pair0573 573 pair_query0573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0573 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0135
    pair0573 2 4 9 15 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0135.permutations pair_query0573.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0135 pair0573 135 573 140 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0573 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 15 4 196 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0143 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15 9 4 72 2 8 21 28 1 (-1)
    (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 15 2 72 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0277 ordered_query1007
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 9 2 196 2 20 19 28 (-1) (-1) 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_00)

theorem coefficient_0135_0627 :
    rowColumnCheck integerGrams directData pair0135 627 = true :=
  row_decoded_column integerGrams directData pair0135 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0627 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0135 pair0627 2 4 10 12 0 0 0 0 0 pair_query0135.permutations pair_query0627.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0135 pair0627 135 627 140 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0135 pair_query0627 holo_map140 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    12 4 68 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 12 10 4 200 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 12 2 200 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 10 2 68 1 20 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )) scalar065_10)

theorem coefficient_0135_0684 :
    rowColumnCheck integerGrams directData pair0135 684 = true :=
  row_decoded_column integerGrams directData pair0135 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair0684 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0135 pair0684 2 4 11 13 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0135.permutations
    pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair0684 135 684 140 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11 13 4 76 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0145 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    13 11 4 192 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0147 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 13 2 192 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0279 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    13 11 2 76 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0281 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0135_1055 :
    rowColumnCheck integerGrams directData pair0135 1055 = true :=
  row_decoded_column integerGrams directData pair0135 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1055 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0135 pair1055 2 4 18 20 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0135.permutations
    pair_query1055.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair1055 135 1055 140 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query1055 holo_map140 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 20 4 2 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0152 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 20 18 4 142 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0154 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 18 20 2 142 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0286 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 18 2 2 1 4 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0172 (by decide +kernel) )) scalar063_03)

theorem coefficient_0135_1377 :
    rowColumnCheck integerGrams directData pair0135 1377 = true :=
  row_decoded_column integerGrams directData pair0135 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1377 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0135 pair1377 2 4 25 27 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0135.permutations
    pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair1377 135 1377 140 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 27 4 34 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0159 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 27 25 4 174 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0161 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 25 27 2 174 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0293 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    27 25 2 34 1 4 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0172 (by decide +kernel) )) scalar063_03)

theorem coefficient_0135_1650 :
    rowColumnCheck integerGrams directData pair0135 1650 = true :=
  row_decoded_column integerGrams directData pair0135 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1650 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0135 pair1650 2 4 32 34 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0135.permutations
    pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair1650 135 1650 140 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 34 4 32 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0166 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 34 32 4 172 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0168 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 32 34 2 172 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0300 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    34 32 2 32 1 4 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0302 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0172 (by decide +kernel) )) scalar063_03)

theorem coefficient_0135_1874 :
    rowColumnCheck integerGrams directData pair0135 1874 = true :=
  row_decoded_column integerGrams directData pair0135 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair1874 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0135 pair1874 2 4 39 41 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0135.permutations
    pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair1874 135 1874 140 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 41 4 1 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0173 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 41 39 4 141 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0175 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 39 41 2 141 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0307 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 39 2 1 1 4 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0309 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0172 (by decide +kernel) )) scalar063_03)

theorem coefficient_0135_2109 :
    rowColumnCheck integerGrams directData pair0135 2109 = true :=
  row_decoded_column integerGrams directData pair0135 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair2109 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0135 pair2109 2 4 49 51 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0135.permutations
    pair_query2109.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair2109 135 2109 140 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query2109 holo_map140 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 51 4 17 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0183 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 51 49 4 157 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0185 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 49 51 2 157 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0317 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    51 49 2 17 1 4 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0172 (by decide +kernel) )) scalar063_03)

theorem coefficient_0135_2244 :
    rowColumnCheck integerGrams directData pair0135 2244 = true :=
  row_decoded_column integerGrams directData pair0135 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0135 pair2244 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0135 pair2244 2 4 59 61 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0135.permutations
    pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData pair0135 pair2244 135 2244 140 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0135
    pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 61 4 16 1 2 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0193 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0094 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 61 59 4 156 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0195 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 59 61 2 156 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0327 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    61 59 2 16 1 4 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0172 (by decide +kernel) )) scalar063_03)

theorem coefficient_0136_0007 :
    rowColumnCheck integerGrams directData pair0136 7 = true :=
  row_decoded_column integerGrams directData pair0136 pair0007 7 pair_query0007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair0007 2 5 0 7 0 0 0 0 0 pair_query0136.permutations pair_query0007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair0007 136 7 132 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0007 holo_map132 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 7
    5 136 1 10 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0431 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 7 0 5 12 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 7 2 12 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0335 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 0 2 136 1 21 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_0072 :
    rowColumnCheck integerGrams directData pair0136 72 = true :=
  row_decoded_column integerGrams directData pair0136 pair0072 72 pair_query0072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0072 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0136 pair0072 2 5 1 6 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0136.permutations
    pair_query0072.permutations (row_hnum_of_cached_queries integerGrams directData pair0136 pair0072 136 72 132 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0136 pair_query0072 holo_map132 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 6 5 128 1 20 21 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0821 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 6 1 5 4 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 6 2 4 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0336 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 6 1 2 128 1 31 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0341 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270 (by decide +kernel) )) scalar030_02)

theorem coefficient_0136_0136 :
    rowColumnCheck integerGrams directData pair0136 136 = true :=
  row_decoded_column integerGrams directData pair0136 pair0136 136 pair_query0136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0136 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0136 pair0136 2 5 2 5 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0136.permutations
    pair_query0136.permutations (row_hnum_of_cached_queries integerGrams directData pair0136 pair0136 136 136 132 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0136
    pair_query0136 holo_map132 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 5 5 0 0 2 5 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 5 2 5 132 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0139 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 5 2 132 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0337 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    5 2 2 0 0 5 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0340 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0337 (by decide +kernel) )) scalar047_03)

theorem coefficient_0136_0199 :
    rowColumnCheck integerGrams directData pair0136 199 = true :=
  row_decoded_column integerGrams directData pair0136 pair0199 199 pair_query0199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair0199 2 5 3 4 0 0 0 0 0 pair_query0136.permutations pair_query0199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair0199 136 199 132 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0199 holo_map132 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    4 5 8 1 20 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 4 3 5 140 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0206 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 3 4 2 140 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 3 2 8 1 11 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_0515 :
    rowColumnCheck integerGrams directData pair0136 515 = true :=
  row_decoded_column integerGrams directData pair0136 pair0515 515 pair_query0515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0515 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0136 pair0515 2 5 8 15 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0136.permutations
    pair_query0515.permutations (row_hnum_of_cached_queries integerGrams directData pair0136 pair0515 136 515 132 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0136
    pair_query0515 holo_map132 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 15 5 204 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0142 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 8 5 72 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0149 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 15 2 72 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0343
    ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 8 2 204 2 22 10 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0350 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0136_0572 :
    rowColumnCheck integerGrams directData pair0136 572 = true :=
  row_decoded_column integerGrams directData pair0136 pair0572 572 pair_query0572.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0572 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair0572 2 5 9 14 0 0 0 0 0 pair_query0136.permutations pair_query0572.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair0572 136 572 132 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0572 holo_map132 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    2 9 14 5 196 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 14 9 5 64 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 14 2 64 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 9 2 196 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_0628 :
    rowColumnCheck integerGrams directData pair0136 628 = true :=
  row_decoded_column integerGrams directData pair0136 pair0628 628 pair_query0628.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0628 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair0628 2 5 10 13 0 0 0 0 0 pair_query0136.permutations pair_query0628.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair0628 136 628 132 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0628 holo_map132 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    2 10 13 5 68 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 13 10 5 192 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 13 2 192 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 10 2 68 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_0683 :
    rowColumnCheck integerGrams directData pair0136 683 = true :=
  row_decoded_column integerGrams directData pair0136 pair0683 683 pair_query0683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair0683 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136
    pair0683 2 5 11 12 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0136.permutations pair_query0683.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0136 pair0683 136 683 132 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0136 pair_query0683 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11 12 5 76 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0145 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 11 5 200 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 12 2 200 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0346 ordered_query0806 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 11 2 76 2 21 19 28 (-1) 1 (-34242231940427512342629963675)
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_01)

theorem coefficient_0136_1103 :
    rowColumnCheck integerGrams directData pair0136 1103 = true :=
  row_decoded_column integerGrams directData pair0136 pair1103 1103 pair_query1103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair1103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair1103 2 5 19 20 0 0 0 0 0 pair_query0136.permutations pair_query1103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair1103 136 1103 132 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query1103 holo_map132 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 20 5 10 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 20 19 5 142 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 20 2 142 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0354 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 19 2 10 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_1418 :
    rowColumnCheck integerGrams directData pair0136 1418 = true :=
  row_decoded_column integerGrams directData pair0136 pair1418 1418 pair_query1418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair1418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair1418 2 5 26 27 0 0 0 0 0 pair_query0136.permutations pair_query1418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair1418 136 1418 132 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query1418 holo_map132 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 27 5 42 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 26 5 174 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 27 2 174 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0361 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 26 2 42 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_1684 :
    rowColumnCheck integerGrams directData pair0136 1684 = true :=
  row_decoded_column integerGrams directData pair0136 pair1684 1684 pair_query1684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair1684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair1684 2 5 33 34 0 0 0 0 0 pair_query0136.permutations pair_query1684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair1684 136 1684 132 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query1684 holo_map132 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 34 5 40 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 33 5 172 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 34 2 172 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0368 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 33 2 40 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_1901 :
    rowColumnCheck integerGrams directData pair0136 1901 = true :=
  row_decoded_column integerGrams directData pair0136 pair1901 1901 pair_query1901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair1901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair1901 2 5 40 41 0 0 0 0 0 pair_query0136.permutations pair_query1901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair1901 136 1901 132 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query1901 holo_map132 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 41 5 9 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 41 40 5 141 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 41 2 141 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0375 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 40 2 9 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query2682 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_2126 :
    rowColumnCheck integerGrams directData pair0136 2126 = true :=
  row_decoded_column integerGrams directData pair0136 pair2126 2126 pair_query2126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair2126 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair2126 2 5 50 51 0 0 0 0 0 pair_query0136.permutations pair_query2126.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair2126 136 2126 132 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query2126 holo_map132 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 51 5 25 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 50 5 157 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 51 2 157 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0385 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 50 2 25 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query3352 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0136_2251 :
    rowColumnCheck integerGrams directData pair0136 2251 = true :=
  row_decoded_column integerGrams directData pair0136 pair2251 2251 pair_query2251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0136 pair2251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0136 pair2251 2 5 60 61 0 0 0 0 0 pair_query0136.permutations pair_query2251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0136 pair2251 136 2251 132 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0136 pair_query2251 holo_map132 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 61 5 24 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 60 5 156 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 60 61 2 156 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0395 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 60 2 24 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0396 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_0004 :
    rowColumnCheck integerGrams directData pair0137 4 = true :=
  row_decoded_column integerGrams directData pair0137 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0004 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0137 pair0004 2 6 0 4 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0137.permutations
    pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData pair0137 pair0004 137 4 4 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0137
    pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 4 6 136 1 10 1 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0401 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    4 0 6 140 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0138 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 4 2 140 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0402
    ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 0 2 136 1 11 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0406 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0440
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0137_0071 :
    rowColumnCheck integerGrams directData pair0137 71 = true :=
  row_decoded_column integerGrams directData pair0137 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0071 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0137 pair0071 2 6 1 5 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0137.permutations
    pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData pair0137 pair0071 137 71 4 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0137
    pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 5 6 128 1 20 31 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0831 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 5 1 6 132 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0139 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 5 2 132 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0403 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 5 1 2 128 1 21 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0407 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0870 (by decide +kernel) )) scalar057_01)

theorem coefficient_0137_0137 :
    rowColumnCheck integerGrams directData pair0137 137 = true :=
  row_decoded_column integerGrams directData pair0137 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0137 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0137 pair0137 2 6 2 6 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0137.permutations
    pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData pair0137 pair0137 137 137 4 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0137
    pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 6 6 0 0 2 6 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0140 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 6 2 6 4 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 6 2 4 1 12 12 40 1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
    ordered_query0404 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 2 2 0 0 6 2 67 1 1
    (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0408 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0404 (by decide +kernel) )) scalar057_06)

theorem coefficient_0137_0202 :
    rowColumnCheck integerGrams directData pair0137 202 = true :=
  row_decoded_column integerGrams directData pair0137 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0202 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0137 pair0202 2 6 3 7 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0137.permutations
    pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData pair0137 pair0202 137 202 4 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0137
    pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 7 6 8 1 20 31 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0831 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    7 3 6 12 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0141 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 7 2 12 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0405
    ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 3 2 8 1 21 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0409 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0870
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0137_0512 :
    rowColumnCheck integerGrams directData pair0137 512 = true :=
  row_decoded_column integerGrams directData pair0137 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0512 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair0512 2 6 8 12 0 0 0 0 0 pair_query0137.permutations pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair0512 137 512 4 1 2 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 12
    6 204 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 12 8 6 200 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 12 2 200 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 8 2 204 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0538 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_0571 :
    rowColumnCheck integerGrams directData pair0137 571 = true :=
  row_decoded_column integerGrams directData pair0137 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0571 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair0571 2 6 9 13 0 0 0 0 0 pair_query0137.permutations pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair0571 137 571 4 1 2 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 13
    6 196 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 13 9 6 192 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 13 2 192 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 9 2 196 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_0629 :
    rowColumnCheck integerGrams directData pair0137 629 = true :=
  row_decoded_column integerGrams directData pair0137 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0629 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair0629 2 6 10 14 0 0 0 0 0 pair_query0137.permutations pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair0629 137 629 4 1 2 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 14
    6 68 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 14 10 6 64 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0102
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 14 2 64 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 10 2 68 1 22 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_0686 :
    rowColumnCheck integerGrams directData pair0137 686 = true :=
  row_decoded_column integerGrams directData pair0137 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair0686 2 6 11 15 0 0 0 0 0 pair_query0137.permutations pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair0686 137 686 4 1 2 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11 15
    6 76 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 15 11 6 72 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 15 2 72 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 11 2 76 2 22 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_0956 :
    rowColumnCheck integerGrams directData pair0137 956 = true :=
  row_decoded_column integerGrams directData pair0137 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair0956 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137
    pair0956 2 6 16 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0137.permutations pair_query0956.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0137 pair0956 137 956 4 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0137 pair_query0956 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 20 6 138 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 20 16 6 142 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1078 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 16 20 2 142 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0418 ordered_query1342 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 16 2 138 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0422 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0137_1198 :
    rowColumnCheck integerGrams directData pair0137 1198 = true :=
  row_decoded_column integerGrams directData pair0137 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1198 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair1198 2 6 21 22 0 0 0 0 0 pair_query0137.permutations pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair1198 137 1198 4 1 2 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 21
    22 6 206 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 22 21 6 202 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 22 2 202 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0423 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 22 21 2 206 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0424 ordered_query1409 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_1292 :
    rowColumnCheck integerGrams directData pair0137 1292 = true :=
  row_decoded_column integerGrams directData pair0137 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137
    pair1292 2 6 23 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0137.permutations pair_query1292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0137 pair1292 137 1292 4 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1292 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 27 6 170 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 27 23 6 174 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 23 27 2 174 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0425 ordered_query1811 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 23 2 170 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0429 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0137_1499 :
    rowColumnCheck integerGrams directData pair0137 1499 = true :=
  row_decoded_column integerGrams directData pair0137 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair1499 2 6 28 29 0 0 0 0 0 pair_query0137.permutations pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair1499 137 1499 4 1 2 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 28
    29 6 238 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 28 6 234 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 28 29 2 234 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0430 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 29 28 2 238 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0431 ordered_query1878 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_1579 :
    rowColumnCheck integerGrams directData pair0137 1579 = true :=
  row_decoded_column integerGrams directData pair0137 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1579 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137
    pair1579 2 6 30 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0137.permutations pair_query1579.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0137 pair1579 137 1579 4 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1579 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 34 6 168 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 34
    30 6 172 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0168 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 30 34 2 172 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0432
    ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 30 2 168 2 2 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0436 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0137_1751 :
    rowColumnCheck integerGrams directData pair0137 1751 = true :=
  row_decoded_column integerGrams directData pair0137 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair1751 2 6 35 36 0 0 0 0 0 pair_query0137.permutations pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair1751 137 1751 4 1 2 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 35
    36 6 236 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 35 6 232 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 35 36 2 232 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0437 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 36 35 2 236 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0438 ordered_query2347 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_1817 :
    rowColumnCheck integerGrams directData pair0137 1817 = true :=
  row_decoded_column integerGrams directData pair0137 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1817 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137
    pair1817 2 6 37 41 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0137.permutations pair_query1817.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0137 pair1817 137 1817 4 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1817 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 41 6 137 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 41 37 6 141 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0175 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 37 41 2 141 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0439 ordered_query2749 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 37 2 137 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0443 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0137_1954 :
    rowColumnCheck integerGrams directData pair0137 1954 = true :=
  row_decoded_column integerGrams directData pair0137 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair1954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair1954 2 6 42 43 0 0 0 0 0 pair_query0137.permutations pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair1954 137 1954 4 1 2 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 42
    43 6 205 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 43 42 6 201 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 43 2 201 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0444 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 42 2 205 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0445 ordered_query2816 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_2072 :
    rowColumnCheck integerGrams directData pair0137 2072 = true :=
  row_decoded_column integerGrams directData pair0137 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair2072 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137
    pair2072 2 6 47 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0137.permutations pair_query2072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0137 pair2072 137 2072 4 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0137 pair_query2072 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 51 6 153 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 51 47 6 157 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0185 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 47 51 2 157 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0449 ordered_query3419 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 47 2 153 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0453 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0137_2159 :
    rowColumnCheck integerGrams directData pair0137 2159 = true :=
  row_decoded_column integerGrams directData pair0137 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair2159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair2159 2 6 52 53 0 0 0 0 0 pair_query0137.permutations pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair2159 137 2159 4 1 2 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 52
    53 6 221 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 52 6 217 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 52 53 2 217 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0454 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 53 52 2 221 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0455 ordered_query3486 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0137_2227 :
    rowColumnCheck integerGrams directData pair0137 2227 = true :=
  row_decoded_column integerGrams directData pair0137 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair2227 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137
    pair2227 2 6 57 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0137.permutations pair_query2227.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0137 pair2227 137 2227 4 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0137 pair_query2227 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 61 6 152 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0191 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 61
    57 6 156 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0195 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 57 61 2 156 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0459
    ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 57 2 152 2 2 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0463 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0137_2264 :
    rowColumnCheck integerGrams directData pair0137 2264 = true :=
  row_decoded_column integerGrams directData pair0137 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0137 pair2264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0137 pair2264 2 6 62 63 0 0 0 0 0 pair_query0137.permutations pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0137 pair2264 137 2264 4 1 2 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0137 pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 62
    63 6 220 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 62 6 216 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 62 63 2 216 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0464 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 63 62 2 220 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0465 ordered_query4156 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_0005 :
    rowColumnCheck integerGrams directData pair0138 5 = true :=
  row_decoded_column integerGrams directData pair0138 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair0005 2 7 0 5 0 0 0 0 0 pair_query0138.permutations pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair0005 138 5 12 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 5 7
    136 1 10 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0421 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 5 0 7 132 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 0 5 2 132 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0469 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 0 2 136 1 31 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_0070 :
    rowColumnCheck integerGrams directData pair0138 70 = true :=
  row_decoded_column integerGrams directData pair0138 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair0070 2 7 1 4 0 0 0 0 0 pair_query0138.permutations pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair0070 138 70 12 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 4 7
    128 1 20 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 4 1 7 140 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 1 4 2 140 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 1 2 128 1 11 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_0138 :
    rowColumnCheck integerGrams directData pair0138 138 = true :=
  row_decoded_column integerGrams directData pair0138 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0138 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0138 pair0138 2 7 2 7 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0138.permutations
    pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData pair0138 pair0138 138 138 12 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0138
    pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 7 7 0 0 2 7 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0141 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 7 2 7 12 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0141 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2 7 2 12 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0471 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    7 2 2 0 0 7 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0476 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0471 (by decide +kernel) )) scalar047_03)

theorem coefficient_0138_0201 :
    rowColumnCheck integerGrams directData pair0138 201 = true :=
  row_decoded_column integerGrams directData pair0138 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0201 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0138 pair0201 2 7 3 6 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0138.permutations
    pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData pair0138 pair0201 138 201 12 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0138
    pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 6 7 8 1 20 21 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0821 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    6 3 7 4 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 6 2 4 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0472
    ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 3 2 8 1 31 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0475 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270
    (by decide +kernel) )) scalar030_02)

theorem coefficient_0138_0513 :
    rowColumnCheck integerGrams directData pair0138 513 = true :=
  row_decoded_column integerGrams directData pair0138 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0513 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138
    pair0513 2 7 8 13 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0138.permutations pair_query0513.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0138 pair0513 138 513 12 2 8 10 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0138 pair_query0513 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 13 7 204 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 8 7 192 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 13 2 192 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0477 ordered_query0873
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 8 2 204 2 23 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_01)

theorem coefficient_0138_0570 :
    rowColumnCheck integerGrams directData pair0138 570 = true :=
  row_decoded_column integerGrams directData pair0138 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0570 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0138 pair0570 2 7 9 12 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0138.permutations
    pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData pair0138 pair0570 138 570 12 2 8 11 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0138
    pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 12 7 196 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0143 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 12 9 7 200 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0146 ordered_query0610 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 12 2 200 2 27 10 28 1 1 (-8754044484232528676503037730)
    (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0478 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 12 9 2 196 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0481 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0138_0630 :
    rowColumnCheck integerGrams directData pair0138 630 = true :=
  row_decoded_column integerGrams directData pair0138 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0630 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair0630 2 7 10 15 0 0 0 0 0 pair_query0138.permutations pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair0630 138 630 12 2 8 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    15 7 68 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 15 10 7 72 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 15 2 72 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0479 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 10 2 68 1 23 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_0685 :
    rowColumnCheck integerGrams directData pair0138 685 = true :=
  row_decoded_column integerGrams directData pair0138 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair0685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair0685 2 7 11 14 0 0 0 0 0 pair_query0138.permutations pair_query0685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair0685 138 685 12 2 8 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query0685 holo_map012 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    14 7 76 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 14 11 7 64 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 14 2 64 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 11 2 76 2 23 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_1006 :
    rowColumnCheck integerGrams directData pair0138 1006 = true :=
  row_decoded_column integerGrams directData pair0138 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair1006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair1006 2 7 17 20 0 0 0 0 0 pair_query0138.permutations pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair1006 138 1006 12 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17
    20 7 130 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 20 17 7 142 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 20 2 142 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0486 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 17 2 130 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0489 ordered_query1141 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_1335 :
    rowColumnCheck integerGrams directData pair0138 1335 = true :=
  row_decoded_column integerGrams directData pair0138 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair1335 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair1335 2 7 24 27 0 0 0 0 0 pair_query0138.permutations pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair1335 138 1335 12 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24
    27 7 162 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 24 7 174 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 27 2 174 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0493 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 24 2 162 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1610 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_1615 :
    rowColumnCheck integerGrams directData pair0138 1615 = true :=
  row_decoded_column integerGrams directData pair0138 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair1615 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair1615 2 7 31 34 0 0 0 0 0 pair_query0138.permutations pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair1615 138 1615 12 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31
    34 7 160 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 31 7 172 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 34 2 172 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0500 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 31 2 160 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0503 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_1846 :
    rowColumnCheck integerGrams directData pair0138 1846 = true :=
  row_decoded_column integerGrams directData pair0138 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair1846 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair1846 2 7 38 41 0 0 0 0 0 pair_query0138.permutations pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair1846 138 1846 12 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38
    41 7 129 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 41 38 7 141 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 41 2 141 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0507 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 38 2 129 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query2548 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_2091 :
    rowColumnCheck integerGrams directData pair0138 2091 = true :=
  row_decoded_column integerGrams directData pair0138 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair2091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair2091 2 7 48 51 0 0 0 0 0 pair_query0138.permutations pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair2091 138 2091 12 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    51 7 145 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 48 7 157 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 48 51 2 157 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0517 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 48 2 145 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query3218 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0138_2236 :
    rowColumnCheck integerGrams directData pair0138 2236 = true :=
  row_decoded_column integerGrams directData pair0138 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0138 pair2236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0138 pair2236 2 7 58 61 0 0 0 0 0 pair_query0138.permutations pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0138 pair2236 138 2236 12 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0138 pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58
    61 7 144 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 58 7 156 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 58 61 2 156 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0527 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 58 2 144 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0139_0010 :
    rowColumnCheck integerGrams directData pair0139 10 = true :=
  row_decoded_column integerGrams directData pair0139 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0010 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0139 pair0010 2 8 0 10 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0139.permutations
    pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair0010 139 10 204 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 10 8 136 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    10 0 8 68 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0144 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 10 2 68 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0536
    ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 0 2 136 1 2 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0546 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0080
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0139_0077 :
    rowColumnCheck integerGrams directData pair0139 77 = true :=
  row_decoded_column integerGrams directData pair0139 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0139 pair0077 2 8 1 11 0 0 0 0 0 pair_query0139.permutations pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0139 pair0077 139 77 204 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0139 pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    11 8 128 1 20 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 11 1 8 76 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 11 2 76 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0537 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 1 2 128 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )) scalar065_10)

theorem coefficient_0139_0139 :
    rowColumnCheck integerGrams directData pair0139 139 = true :=
  row_decoded_column integerGrams directData pair0139 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0139 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0139
    pair0139 2 8 2 8 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0139.permutations pair_query0139.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0139 pair0139 139 139 204 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0139 pair_query0139 holo_map204 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 8 8 0 0 2 8 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 2 8 204 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 8 2 204 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0538 ordered_query0538 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 2 2 0 0 8 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0538 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0139_0204 :
    rowColumnCheck integerGrams directData pair0139 204 = true :=
  row_decoded_column integerGrams directData pair0139 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0139 pair0204 2 8 3 9 0 0 0 0 0 pair_query0139.permutations pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0139 pair0204 139 204 204 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0139 pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    9 8 8 1 20 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 9 3 8 196 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 8 3 9 2 196 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0539 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 3 2 8 1 2 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )) scalar065_10)

theorem coefficient_0139_0272 :
    rowColumnCheck integerGrams directData pair0139 272 = true :=
  row_decoded_column integerGrams directData pair0139 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0272 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0139 pair0272 2 8 4 14 0 0 0 0 0 pair_query0139.permutations pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0139 pair0272 139 272 204 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0139 pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    4 14 8 140 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0946 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 14 4 8 64 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 14 2 64 1 20 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14 4 2 140 2 20 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query0270 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0139_0335 :
    rowColumnCheck integerGrams directData pair0139 335 = true :=
  row_decoded_column integerGrams directData pair0139 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0335 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0139 pair0335 2 8 5 15 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0139.permutations
    pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair0335 139 335 204 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 15 8 132 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0139 ordered_query1013 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 5 8 72 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0149 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 15 2 72 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0541
    ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15 5 2 132 2 20 19 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0551 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_12)

theorem coefficient_0139_0393 :
    rowColumnCheck integerGrams directData pair0139 393 = true :=
  row_decoded_column integerGrams directData pair0139 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0393 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0139 pair0393 2 8 6 12 0 0 0 0 0 pair_query0139.permutations pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0139 pair0393 139 393 204 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0139 pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    6 12 8 4 1 2 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 12 6 8 200 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0410 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 12 2 200 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 6 2 4 1 20 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )) scalar065_10)

theorem coefficient_0139_0454 :
    rowColumnCheck integerGrams directData pair0139 454 = true :=
  row_decoded_column integerGrams directData pair0139 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair0454 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0139
    pair0454 2 8 7 13 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0139.permutations pair_query0454.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0139 pair0454 139 454 204 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0139 pair_query0454 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7 13 8 12 2 8 25 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0141 ordered_query0879 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 7 8 192 2 8 25 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0477 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 13 2 192 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0543 ordered_query0873
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13 7 2 12 2 20 19 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0549 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_00)

theorem coefficient_0139_1056 :
    rowColumnCheck integerGrams directData pair0139 1056 = true :=
  row_decoded_column integerGrams directData pair0139 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair1056 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0139 pair1056 2 8 18 21 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0139.permutations
    pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair1056 139 1056 204 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 21 8 2 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0152 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 21 18 8 206 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0155 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 18 21 2 206 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0554 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 18 2 2 1 5 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0557 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0212 (by decide +kernel) )) scalar063_03)

theorem coefficient_0139_1378 :
    rowColumnCheck integerGrams directData pair0139 1378 = true :=
  row_decoded_column integerGrams directData pair0139 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair1378 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0139 pair1378 2 8 25 28 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0139.permutations
    pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair1378 139 1378 204 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 28 8 34 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0159 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 28 25 8 238 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0162 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25 28 2 238 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0561 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 25 2 34 1 5 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0212 (by decide +kernel) )) scalar063_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
