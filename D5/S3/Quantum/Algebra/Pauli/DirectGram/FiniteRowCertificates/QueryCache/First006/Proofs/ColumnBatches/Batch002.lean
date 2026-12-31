/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch002.coefficient_0393_1378
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0393_1378 :
    rowColumnCheck integerGrams directData pair0393 1378 = true :=
  row_decoded_column integerGrams directData pair0393 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1378 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair1378 6 12 25 28 0 0 0 0 0 pair_query0393.permutations pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair1378 393 1378 204 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    25 28 12 38 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 28 25 12 234 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0430 ordered_query1687 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 25 28 6 234 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0829 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 28 25 6 38 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query1681 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_1651 :
    rowColumnCheck integerGrams directData pair0393 1651 = true :=
  row_decoded_column integerGrams directData pair0393 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair1651 6 12 32 35 0 0 0 0 0 pair_query0393.permutations pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair1651 393 1651 204 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    32 35 12 36 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0434 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 35 32 12 232 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0437 ordered_query2156 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 32 35 6 232 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0836 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 35 32 6 36 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_1875 :
    rowColumnCheck integerGrams directData pair0393 1875 = true :=
  row_decoded_column integerGrams directData pair0393 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair1875 6 12 39 42 0 0 0 0 0 pair_query0393.permutations pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair1875 393 1875 204 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 42 12 5 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0441 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 42 39 12 201 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0444 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 39 42 6 201 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 39 6 5 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_2110 :
    rowColumnCheck integerGrams directData pair0393 2110 = true :=
  row_decoded_column integerGrams directData pair0393 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair2110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair2110 6 12 49 52 0 0 0 0 0 pair_query0393.permutations pair_query2110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair2110 393 2110 204 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query2110 holo_map204 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    49 52 12 21 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 52 49 12 217 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0454 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49 52 6 217 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 49 6 21 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query3289 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0393_2245 :
    rowColumnCheck integerGrams directData pair0393 2245 = true :=
  row_decoded_column integerGrams directData pair0393 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair2245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0393 pair2245 6 12 59 62 0 0 0 0 0 pair_query0393.permutations pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0393 pair2245 393 2245 204 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0393 pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    59 62 12 20 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 62 59 12 216 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0464 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 59 62 6 216 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 59 6 20 2 9 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0394_0011 :
    rowColumnCheck integerGrams directData pair0394 11 = true :=
  row_decoded_column integerGrams directData pair0394 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0011 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0394
    pair0011 6 13 0 11 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0394.permutations pair_query0011.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0394 pair0011 394 11 196 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0011 holo_map196 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 11 13 140 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query0402 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 0 13 72 2 26 0 28 (-1)
    1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 11 6 72 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0871 ordered_query0743
    mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 0 6 140 2 26 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_04)

theorem coefficient_0394_0076 :
    rowColumnCheck integerGrams directData pair0394 76 = true :=
  row_decoded_column integerGrams directData pair0394 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0394 pair0076 6 13 1 10 0 0 0 0 0 pair_query0394.permutations pair_query0076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0394 pair0076 394 76 196 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0076 holo_map196 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    10 13 132 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 10 1 13 64 1 32 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 10 6 64 1 11 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 1 6 132 2 27 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0881 ordered_query0073
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_0394_0140 :
    rowColumnCheck integerGrams directData pair0394 140 = true :=
  row_decoded_column integerGrams directData pair0394 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0140 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0394 pair0140 6 13 2 9 0 0 0 0 0 pair_query0394.permutations pair_query0140.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0394 pair0140 394 140 196 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0140 holo_map196 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    2 9 13 4 1 12 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 9 2 13 192 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 9 6 192 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 2 6 4 1 31 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1242 (by decide +kernel) )) scalar065_10)

theorem coefficient_0394_0203 :
    rowColumnCheck integerGrams directData pair0394 203 = true :=
  row_decoded_column integerGrams directData pair0394 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0203 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair0203 6 13 3 8 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0394.permutations
    pair_query0203.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair0203 394 203 196 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query0203 holo_map196 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 8 13 12 2 18 20 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0405 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    8 3 13 200 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0410 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 8 6 200 2 18 20 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0874 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    8 3 6 12 2 25 9 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0879 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_0394_0273 :
    rowColumnCheck integerGrams directData pair0394 273 = true :=
  row_decoded_column integerGrams directData pair0394 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0394 pair0273 6 13 4 15 0 0 0 0 0 pair_query0394.permutations pair_query0273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0394 pair0273 394 273 196 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0273 holo_map196 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    4 15 13 136 1 11 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0473 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 15 4 13 76 2 22 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 15 6 76 2 25 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query1011 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 4 6 136 1 23 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query0886 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0921 (by decide +kernel) )) scalar065_10)

theorem coefficient_0394_0334 :
    rowColumnCheck integerGrams directData pair0394 334 = true :=
  row_decoded_column integerGrams directData pair0394 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0334 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0394 pair0334 6 13 5 14 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0394.permutations
    pair_query0334.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair0334 394 334 196 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query0334 holo_map196 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 14 13 128 1 21 23 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0407 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0863 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 14 5 13 68 1 22 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0416 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0901 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 14 6 68 1 31 32 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0876 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1272 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 14 5 6 128 1 33 31 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0885 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1351 (by decide +kernel) )) scalar056_11)

theorem coefficient_0394_0394 :
    rowColumnCheck integerGrams directData pair0394 394 = true :=
  row_decoded_column integerGrams directData pair0394 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0394 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0394
    pair0394 6 13 6 13 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0394.permutations pair_query0394.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0394 pair0394 394 394 196 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0394 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 13 13 0 0 6 13 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 6
    13 196 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 13 6 196 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0877
    ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 6 6 0 0 13 6 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0884 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0877 (by decide +kernel) )) scalar056_15)

theorem coefficient_0394_0453 :
    rowColumnCheck integerGrams directData pair0394 453 = true :=
  row_decoded_column integerGrams directData pair0394 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0453 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0394 pair0453 6 13 7 12 0 0 0 0 0 pair_query0394.permutations pair_query0453.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0394 pair0453 394 453 196 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0453 holo_map196 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    7 12 13 8 1 21 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0843 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 12 7 13 204 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 12 6 204 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0878 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 7 6 8 1 13 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0551 (by decide +kernel) )) scalar065_10)

theorem coefficient_0394_1104 :
    rowColumnCheck integerGrams directData pair0394 1104 = true :=
  row_decoded_column integerGrams directData pair0394 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1104 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair1104 6 13 19 21 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0394.permutations
    pair_query1104.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair1104 394 1104 196 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query1104 holo_map196 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 21 13 14 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0421 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    21 19 13 202 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0423 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 21 6 202 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0890 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    21 19 6 14 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0892 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0394_1419 :
    rowColumnCheck integerGrams directData pair0394 1419 = true :=
  row_decoded_column integerGrams directData pair0394 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1419 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair1419 6 13 26 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0394.permutations
    pair_query1419.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair1419 394 1419 196 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query1419 holo_map196 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 28 13 46 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0428 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    28 26 13 234 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0430 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 28 6 234 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0897 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    28 26 6 46 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0899 ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0394_1685 :
    rowColumnCheck integerGrams directData pair0394 1685 = true :=
  row_decoded_column integerGrams directData pair0394 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1685 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair1685 6 13 33 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0394.permutations
    pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair1685 394 1685 196 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 33 35 13 44 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0435 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    35 33 13 232 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0437 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33 35 6 232 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0904 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    35 33 6 44 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0906 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0394_1902 :
    rowColumnCheck integerGrams directData pair0394 1902 = true :=
  row_decoded_column integerGrams directData pair0394 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1902 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair1902 6 13 40 42 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0394.permutations
    pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair1902 394 1902 196 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 42 13 13 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0442 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    42 40 13 201 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0444 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 42 6 201 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0911 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    42 40 6 13 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0913 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0394_2127 :
    rowColumnCheck integerGrams directData pair0394 2127 = true :=
  row_decoded_column integerGrams directData pair0394 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair2127 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair2127 6 13 50 52 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0394.permutations
    pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair2127 394 2127 196 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 52 13 29 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0452 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    52 50 13 217 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0454 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50 52 6 217 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0921 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    52 50 6 29 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0923 ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0394_2252 :
    rowColumnCheck integerGrams directData pair0394 2252 = true :=
  row_decoded_column integerGrams directData pair0394 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair2252 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0394 pair2252 6 13 60 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0394.permutations
    pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData pair0394 pair2252 394 2252 196 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0394
    pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 62 13 28 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0462 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    62 60 13 216 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0464 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60 62 6 216 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0931 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    62 60 6 28 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0933 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0395_0008 :
    rowColumnCheck integerGrams directData pair0395 8 = true :=
  row_decoded_column integerGrams directData pair0395 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair0008 6 14 0 8 0 0 0 0 0 pair_query0395.permutations pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair0008 395 8 68 1 12 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 8
    14 140 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0402 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 8 0 14 200 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 8 6 200 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 0 6 140 2 25 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0006 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_0075 :
    rowColumnCheck integerGrams directData pair0395 75 = true :=
  row_decoded_column integerGrams directData pair0395 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair0075 6 14 1 9 0 0 0 0 0 pair_query0395.permutations pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair0075 395 75 68 1 12 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    9 14 132 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 9 1 14 192 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 9 6 192 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 1 6 132 2 26 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0073
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_0141 :
    rowColumnCheck integerGrams directData pair0395 141 = true :=
  row_decoded_column integerGrams directData pair0395 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0141 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair0141 6 14 2 10 0 0 0 0 0 pair_query0395.permutations pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair0141 395 141 68 1 12 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    10 14 4 1 12 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 10 2 14 64 1 32 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1282
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 10 6 64 1 12 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 2 6 4 1 32 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1282 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_0206 :
    rowColumnCheck integerGrams directData pair0395 206 = true :=
  row_decoded_column integerGrams directData pair0395 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair0206 6 14 3 11 0 0 0 0 0 pair_query0395.permutations pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair0206 395 206 68 1 12 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    11 14 12 2 18 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 11 3 14 72 2 26 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 11 6 72 2 18 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 3 6 12 2 26 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_0270 :
    rowColumnCheck integerGrams directData pair0395 270 = true :=
  row_decoded_column integerGrams directData pair0395 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0270 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair0270 6 14 4 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0395.permutations
    pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair0270 395 270 68 1 12 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 12 14 136 1 11 3 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0406 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0443 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 12 4 14 204 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0414 ordered_query0282 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 12 6 204 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0942 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 12 4 6 136 1 13 1 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0950 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0521 (by decide +kernel) )) scalar065_11)

theorem coefficient_0395_0333 :
    rowColumnCheck integerGrams directData pair0395 333 = true :=
  row_decoded_column integerGrams directData pair0395 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0333 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair0333 6 14 5 13 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0395.permutations
    pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair0333 395 333 68 1 12 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0395
    pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 13 14 128 1 21 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    13 5 14 196 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0415 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 13 6 196 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0943
    ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 5 6 128 1 23 31 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0951 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0951
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0395_0395 :
    rowColumnCheck integerGrams directData pair0395 395 = true :=
  row_decoded_column integerGrams directData pair0395 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0395 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395
    pair0395 6 14 6 14 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0395.permutations pair_query0395.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0395 pair0395 395 395 68 1 12 12 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0395 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 14 14 0 0 6 14 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 6
    14 68 1 22 22 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0902 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 14 6 68 1 32 32 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0944
    ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 6 6 0 0 14 6 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0952 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0944 (by decide +kernel) )) scalar065_14)

theorem coefficient_0395_0456 :
    rowColumnCheck integerGrams directData pair0395 456 = true :=
  row_decoded_column integerGrams directData pair0395 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0456 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair0456 6 14 7 15 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0395.permutations
    pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair0456 395 456 68 1 12 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0395
    pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 15 14 8 1 21 33 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0409 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0873 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    15 7 14 76 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0417 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 15 6 76 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 7 6 8 1 23 31 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0951 (by decide +kernel) )) scalar065_13)

theorem coefficient_0395_0957 :
    rowColumnCheck integerGrams directData pair0395 957 = true :=
  row_decoded_column integerGrams directData pair0395 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair0957 6 14 16 21 0 0 0 0 0 pair_query0395.permutations pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair0957 395 957 68 1 12 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    16 21 14 142 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 21 16 14 202 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0423 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 16 21 6 202 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 16 6 142 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0959 ordered_query1078 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_1152 :
    rowColumnCheck integerGrams directData pair0395 1152 = true :=
  row_decoded_column integerGrams directData pair0395 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1152 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair1152 6 14 20 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0395.permutations
    pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair1152 395 1152 68 1 12 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 22 14 138 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0422 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 22 20 14 206 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0424 ordered_query1354 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 22 6 206 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0958 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 22 20 6 138 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0960 ordered_query1346 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0395_1293 :
    rowColumnCheck integerGrams directData pair0395 1293 = true :=
  row_decoded_column integerGrams directData pair0395 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair1293 6 14 23 28 0 0 0 0 0 pair_query0395.permutations pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair1293 395 1293 68 1 12 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    23 28 14 174 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 28 23 14 234 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0430 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 23 28 6 234 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 23 6 174 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0966 ordered_query1547 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_1460 :
    rowColumnCheck integerGrams directData pair0395 1460 = true :=
  row_decoded_column integerGrams directData pair0395 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1460 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair1460 6 14 27 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0395.permutations
    pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair1460 395 1460 68 1 12 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 29 14 170 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0429 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 29 27 14 238 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0431 ordered_query1823 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 29 6 238 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0965 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 29 27 6 170 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0967 ordered_query1815 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0395_1580 :
    rowColumnCheck integerGrams directData pair0395 1580 = true :=
  row_decoded_column integerGrams directData pair0395 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair1580 6 14 30 35 0 0 0 0 0 pair_query0395.permutations pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair1580 395 1580 68 1 12 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    30 35 14 172 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 35 30 14 232 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0437 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 30 35 6 232 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 30 6 172 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0973 ordered_query2016 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_1719 :
    rowColumnCheck integerGrams directData pair0395 1719 = true :=
  row_decoded_column integerGrams directData pair0395 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1719 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair1719 6 14 34 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0395.permutations
    pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair1719 395 1719 68 1 12 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 36 14 168 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0436 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 36 34 14 236 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0438 ordered_query2292 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 36 6 236 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0972 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 36 34 6 168 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0974 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0395_1818 :
    rowColumnCheck integerGrams directData pair0395 1818 = true :=
  row_decoded_column integerGrams directData pair0395 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair1818 6 14 37 42 0 0 0 0 0 pair_query0395.permutations pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair1818 395 1818 68 1 12 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 42 14 141 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 42 37 14 201 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0444 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 37 42 6 201 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 37 6 141 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0980 ordered_query2485 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_1929 :
    rowColumnCheck integerGrams directData pair0395 1929 = true :=
  row_decoded_column integerGrams directData pair0395 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1929 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair1929 6 14 41 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0395.permutations
    pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair1929 395 1929 68 1 12 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 43 14 137 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0443 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 43 41 14 205 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0445 ordered_query2761 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 43 6 205 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0979 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 43 41 6 137 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0981 ordered_query2753 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0395_2073 :
    rowColumnCheck integerGrams directData pair0395 2073 = true :=
  row_decoded_column integerGrams directData pair0395 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair2073 6 14 47 52 0 0 0 0 0 pair_query0395.permutations pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair2073 395 2073 68 1 12 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    47 52 14 157 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 52 47 14 217 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0454 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 47 52 6 217 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 47 6 157 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0990 ordered_query3155 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_2144 :
    rowColumnCheck integerGrams directData pair0395 2144 = true :=
  row_decoded_column integerGrams directData pair0395 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2144 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair2144 6 14 51 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0395.permutations
    pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair2144 395 2144 68 1 12 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 53 14 153 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0453 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 53 51 14 221 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0455 ordered_query3431 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 53 6 221 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0989 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 53 51 6 153 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0991 ordered_query3423 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0395_2228 :
    rowColumnCheck integerGrams directData pair0395 2228 = true :=
  row_decoded_column integerGrams directData pair0395 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0395 pair2228 6 14 57 62 0 0 0 0 0 pair_query0395.permutations pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0395 pair2228 395 2228 68 1 12 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    57 62 14 156 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 62 57 14 216 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0464 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 57 62 6 216 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0995 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 57 6 156 3 6 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1000 ordered_query3825 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0395_2259 :
    rowColumnCheck integerGrams directData pair0395 2259 = true :=
  row_decoded_column integerGrams directData pair0395 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2259 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0395 pair2259 6 14 61 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0395.permutations
    pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData pair0395 pair2259 395 2259 68 1 12 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0395 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 63 14 152 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0463 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 61 14 220 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0465 ordered_query4101 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 63 6 220 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0999 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 63 61 6 152 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1001 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_0396_0009 :
    rowColumnCheck integerGrams directData pair0396 9 = true :=
  row_decoded_column integerGrams directData pair0396 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0009 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0396 pair0009 6 15 0 9 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0396.permutations
    pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData pair0396 pair0009 396 9 76 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0396
    pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 9 15 140 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    9 0 15 192 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0411 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 9 6 192 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1005
    ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 0 6 140 2 27 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1014 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0396_0074 :
    rowColumnCheck integerGrams directData pair0396 74 = true :=
  row_decoded_column integerGrams directData pair0396 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0074 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692) +
    (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair0074 6 15 1 8 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0396.permutations pair_query0074.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair0074 396 74 76 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0074 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 8 15 132 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0403 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 1 15 200 2 25 8 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0410 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 8 6 200 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0542
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 1 6 132 2 25 9 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_00)

theorem coefficient_0396_0142 :
    rowColumnCheck integerGrams directData pair0396 142 = true :=
  row_decoded_column integerGrams directData pair0396 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0142 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396 pair0142 6 15 2 11 0 0 0 0 0 pair_query0396.permutations pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0396 pair0142 396 142 76 2 12 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    11 15 4 1 12 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0503 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 11 2 15 72 2 26 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0413 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 11 6 72 2 19 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 2 6 4 1 33 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1322 (by decide +kernel) )) scalar065_10)

theorem coefficient_0396_0205 :
    rowColumnCheck integerGrams directData pair0396 205 = true :=
  row_decoded_column integerGrams directData pair0396 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0205 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396 pair0205 6 15 3 10 0 0 0 0 0 pair_query0396.permutations pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0396 pair0205 396 205 76 2 12 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    10 15 12 2 18 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 10 3 15 64 1 32 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 10 6 64 1 13 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 3 6 12 2 27 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1015 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_0396_0271 :
    rowColumnCheck integerGrams directData pair0396 271 = true :=
  row_decoded_column integerGrams directData pair0396 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0271 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396 pair0271 6 15 4 13 0 0 0 0 0 pair_query0396.permutations pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0396 pair0271 396 271 76 2 12 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    6 4 13 15 136 1 11 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 13 4 15 196 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 13 6 196 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 4 6 136 1 33 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) )) scalar065_10)

theorem coefficient_0396_0332 :
    rowColumnCheck integerGrams directData pair0396 332 = true :=
  row_decoded_column integerGrams directData pair0396 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0332 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396 pair0332 6 15 5 12 0 0 0 0 0 pair_query0396.permutations pair_query0332.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0396 pair0332 396 332 76 2 12 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0332 holo_map076 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    6 5 12 15 128 1 21 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0843 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 12 5 15 204 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 12 6 204 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 5 6 128 1 13 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0551 (by decide +kernel) )) scalar065_10)

theorem coefficient_0396_0396 :
    rowColumnCheck integerGrams directData pair0396 396 = true :=
  row_decoded_column integerGrams directData pair0396 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0396 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair0396 6 15 6 15 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0396.permutations pair_query0396.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair0396 396 396 76 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0396 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 15 15 0 0 6 15 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 6
    15 76 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 15 6 76 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1011
    ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 6 6 0 0 15 6 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1011 (by decide +kernel) )) scalar056_15)

theorem coefficient_0396_0455 :
    rowColumnCheck integerGrams directData pair0396 455 = true :=
  row_decoded_column integerGrams directData pair0396 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0455 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0396 pair0455 6 15 7 14 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0396.permutations
    pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData pair0396 pair0455 396 455 76 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query0396 pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 14 15 8 1 21 23 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0409 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0863 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 14 7 15 68 1 22 23 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0416 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0903 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 14 6 68 1 33 32 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1012 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1352 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 14 7 6 8 1 33 31 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1019 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1351 (by decide +kernel) )) scalar056_11)

theorem coefficient_0396_1007 :
    rowColumnCheck integerGrams directData pair0396 1007 = true :=
  row_decoded_column integerGrams directData pair0396 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1007 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair1007 6 15 17 21 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0396.permutations pair_query1007.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair1007 396 1007 76 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1007 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 21 15 134 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0419 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 17 15 202 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0423 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 21 6 202 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1022 ordered_query1413
    mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 17 6 134 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1026 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0396_1336 :
    rowColumnCheck integerGrams directData pair0396 1336 = true :=
  row_decoded_column integerGrams directData pair0396 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1336 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair1336 6 15 24 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0396.permutations pair_query1336.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair1336 396 1336 76 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1336 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 24 28 15 166 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0426 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 28 24 15 234 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0430 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 28 6 234 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1882
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 24 6 166 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1033 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0396_1616 :
    rowColumnCheck integerGrams directData pair0396 1616 = true :=
  row_decoded_column integerGrams directData pair0396 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1616 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair1616 6 15 31 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0396.permutations pair_query1616.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair1616 396 1616 76 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1616 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 31 35 15 164 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0433 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 35 31 15 232 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0437 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 35 6 232 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1036 ordered_query2351
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 31 6 164 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1040 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0396_1847 :
    rowColumnCheck integerGrams directData pair0396 1847 = true :=
  row_decoded_column integerGrams directData pair0396 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1847 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair1847 6 15 38 42 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0396.permutations pair_query1847.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair1847 396 1847 76 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1847 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 42 15 133 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0440 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 38 15 201 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0444 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 42 6 201 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1043 ordered_query2820
    mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 38 6 133 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1047 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0396_2092 :
    rowColumnCheck integerGrams directData pair0396 2092 = true :=
  row_decoded_column integerGrams directData pair0396 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair2092 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair2092 6 15 48 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0396.permutations pair_query2092.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair2092 396 2092 76 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query2092 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 52 15 149 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0450 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 52 48 15 217 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0454 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 52 6 217 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1053 ordered_query3490
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 48 6 149 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1057 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0396_2237 :
    rowColumnCheck integerGrams directData pair0396 2237 = true :=
  row_decoded_column integerGrams directData pair0396 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair2237 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0396
    pair2237 6 15 58 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0396.permutations pair_query2237.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0396 pair2237 396 2237 76 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0396 pair_query2237 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 62 15 148 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0460 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 62 58 15 216 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0464 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 62 6 216 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1063 ordered_query4160
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 58 6 148 3 6 10 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1067 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0397_0151 :
    rowColumnCheck integerGrams directData pair0397 151 = true :=
  row_decoded_column integerGrams directData pair0397 pair0151 151 pair_query0151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0151 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397
    pair0151 6 16 2 20 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0397.permutations pair_query0151.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0397 pair0151 397 151 142 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0151 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 20 16 4 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0404 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 2 16 138 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0422 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 2 20 6 138 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1074 ordered_query1346 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 2 6 4 1 4 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0162 (by decide +kernel) )) scalar036_02)

theorem coefficient_0397_0276 :
    rowColumnCheck integerGrams directData pair0397 276 = true :=
  row_decoded_column integerGrams directData pair0397 pair0276 276 pair_query0276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0276 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397
    pair0276 6 16 4 18 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0397.permutations pair_query0276.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0397 pair0276 397 276 142 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0276 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 18 16 136 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0406 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 4 16 6 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0420 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 4 18 6 6 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1076 ordered_query1212 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 4 6 136 1 4 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0161 (by decide +kernel) )) scalar036_02)

theorem coefficient_0397_0339 :
    rowColumnCheck integerGrams directData pair0397 339 = true :=
  row_decoded_column integerGrams directData pair0397 pair0339 339 pair_query0339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397 pair0339 6 16 5 19 0 0 0 0 0 pair_query0397.permutations pair_query0339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0397 pair0339 397 339 142 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0339 holo_map142 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5
    19 16 128 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 19 5 16 14 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0421 ordered_query0351 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 5 19 6 14 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1077 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 5 6 128 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )) scalar065_10)

theorem coefficient_0397_0397 :
    rowColumnCheck integerGrams directData pair0397 397 = true :=
  row_decoded_column integerGrams directData pair0397 pair0397 397 pair_query0397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0397 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0397 pair0397 6 16 6 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0397.permutations
    pair_query0397.permutations (row_hnum_of_cached_queries integerGrams directData pair0397 pair0397 397 397 142 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0397
    pair_query0397 holo_map142 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 16 16 0 0 6 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0408 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0418 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 16 6 16 142 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0418 ordered_query0418 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 6 16 6 142 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1078 ordered_query1078 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 6 6 0 0 16 6 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1078 (by decide +kernel) )) scalar036_03)

theorem coefficient_0397_0458 :
    rowColumnCheck integerGrams directData pair0397 458 = true :=
  row_decoded_column integerGrams directData pair0397 pair0458 458 pair_query0458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0458 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397 pair0458 6 16 7 17 0 0 0 0 0 pair_query0397.permutations pair_query0458.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0397 pair0458 397 458 142 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0458 holo_map142 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    17 16 8 1 21 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 17 7 16 134 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0419 ordered_query0485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0056
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 7 17 6 134 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1079 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 7 6 8 1 4 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )) scalar065_10)

theorem coefficient_0397_0637 :
    rowColumnCheck integerGrams directData pair0397 637 = true :=
  row_decoded_column integerGrams directData pair0397 pair0637 637 pair_query0637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0637 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397 pair0637 6 16 10 22 0 0 0 0 0 pair_query0397.permutations pair_query0637.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0397 pair0637 397 637 142 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0637 holo_map142 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 22
    16 64 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 22 10 16 206 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0424 ordered_query0686 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 10 22 6 206 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1082 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 10 6 64 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_0397_0854 :
    rowColumnCheck integerGrams directData pair0397 854 = true :=
  row_decoded_column integerGrams directData pair0397 pair0854 854 pair_query0854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0854 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397 pair0854 6 16 14 21 0 0 0 0 0 pair_query0397.permutations pair_query0854.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0397 pair0854 397 854 142 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0854 holo_map142 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 21
    16 68 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 21 14 16 202 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0423 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 14 21 6 202 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1086 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 14 6 68 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0397_1384 :
    rowColumnCheck integerGrams directData pair0397 1384 = true :=
  row_decoded_column integerGrams directData pair0397 pair1384 1384 pair_query1384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair1384 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397 pair1384 6 16 25 34 0 0 0 0 0 pair_query0397.permutations pair_query1384.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0397 pair1384 397 1384 142 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0397 pair_query1384 holo_map142 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25
    34 16 38 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query2294 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 34 25 16 168 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0436 ordered_query1691 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 25 34 6 168 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1097 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 34 25 6 38 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1106 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0397_1463 :
    rowColumnCheck integerGrams directData pair0397 1463 = true :=
  row_decoded_column integerGrams directData pair0397 pair1463 1463 pair_query1463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair1463 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0397 pair1463 6 16 27 32 0 0 0 0 0 pair_query0397.permutations pair_query1463.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0397 pair1463 397 1463 142 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0397 pair_query1463 holo_map142 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27
    32 16 170 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0429 ordered_query2160 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 32 27 16 36 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0434 ordered_query1825 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 27 32 6 36 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1099 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 32 27 6 170 2 20 11 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1104 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0398_0215 :
    rowColumnCheck integerGrams directData pair0398 215 = true :=
  row_decoded_column integerGrams directData pair0398 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0215 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0398 pair0215 6 17 3 20 0 0 0 0 0 pair_query0398.permutations pair_query0215.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0398 pair0215 398 215 134 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0215 holo_map134 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    20 17 12 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 20 3 17 138 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0422 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 20 6 138 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 3 6 12 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) )) scalar065_10)

theorem coefficient_0398_0277 :
    rowColumnCheck integerGrams directData pair0398 277 = true :=
  row_decoded_column integerGrams directData pair0398 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0277 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0398 pair0277 6 17 4 19 0 0 0 0 0 pair_query0398.permutations pair_query0277.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0398 pair0277 398 277 134 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0277 holo_map134 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4
    19 17 136 1 11 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 19 4 17 14 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0421 ordered_query0285 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 4 19 6 14 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1143 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 4 6 136 1 24 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) )) scalar065_10)

theorem coefficient_0398_0338 :
    rowColumnCheck integerGrams directData pair0398 338 = true :=
  row_decoded_column integerGrams directData pair0398 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0338 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0398
    pair0338 6 17 5 18 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0398.permutations pair_query0338.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0398 pair0338 398 338 134 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0338
    holo_map134 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 18 17 128 1 21 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0864 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    18 5 17 6 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0420 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5 18 6 6 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1144
    ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 5 6 128 1 34 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1391
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0398_0398 :
    rowColumnCheck integerGrams directData pair0398 398 = true :=
  row_decoded_column integerGrams directData pair0398 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0398 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0398
    pair0398 6 17 6 17 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0398.permutations pair_query0398.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0398 pair0398 398 398 134 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0398 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 17 17 0 0 6 17 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 6
    17 134 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0419 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 17 6 134 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1145
    ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 6 6 0 0 17 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1156 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1145 (by decide +kernel) )) scalar056_13)

theorem coefficient_0398_0457 :
    rowColumnCheck integerGrams directData pair0398 457 = true :=
  row_decoded_column integerGrams directData pair0398 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0457 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0398 pair0457 6 17 7 16 0 0 0 0 0 pair_query0398.permutations pair_query0457.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0398 pair0457 398 457 134 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0457 holo_map134 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    16 17 8 1 21 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0844 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 16 7 17 142 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0040
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 16 6 142 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1146 ordered_query1078 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 7 6 8 1 14 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_0398_0693 :
    rowColumnCheck integerGrams directData pair0398 693 = true :=
  row_decoded_column integerGrams directData pair0398 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0693 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0398 pair0693 6 17 11 22 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0398.permutations
    pair_query0693.permutations (row_hnum_of_cached_queries integerGrams directData pair0398 pair0693 398 693 134 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0398
    pair_query0693 holo_map134 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 22 17 72 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    22 11 17 206 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0424 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 22 6 206 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1150 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    22 11 6 72 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1161 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) )) scalar056_02)

theorem coefficient_0398_0906 :
    rowColumnCheck integerGrams directData pair0398 906 = true :=
  row_decoded_column integerGrams directData pair0398 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0906 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0398
    pair0906 6 17 15 21 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0398.permutations pair_query0906.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0398 pair0906 398 906 134 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0906 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 21 17 76 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0417 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 15 17 202 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0423 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 21 6 202 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1154 ordered_query1413
    mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 15 6 76 2 2 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1160 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
