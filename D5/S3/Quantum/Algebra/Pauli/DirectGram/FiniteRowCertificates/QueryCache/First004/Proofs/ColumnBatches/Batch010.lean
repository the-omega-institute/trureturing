/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch010.coefficient_0312_1229
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0312_1229 :
    rowColumnCheck integerGrams directData pair0312 1229 = true :=
  row_decoded_column integerGrams directData pair0312 pair1229 1229 pair_query1229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312 pair1229 4 54 21 53 0 0 0 0 0 pair_query0312.permutations pair_query1229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0312 pair1229 312 1229 23 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1229 holo_map023 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 53
    54 66 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 53 21 54 85 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 53 4 85 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3639 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 53 21 4 66 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3671 ordered_query1411 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0312_1273 :
    rowColumnCheck integerGrams directData pair0312 1273 = true :=
  row_decoded_column integerGrams directData pair0312 pair1273 1273 pair_query1273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312 pair1273 4 54 22 52 0 0 0 0 0 pair_query0312.permutations pair_query1273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0312 pair1273 312 1273 23 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1273 holo_map023 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 52
    54 70 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 52 22 54 81 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 52 4 81 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3640 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 22 4 70 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3670 ordered_query1478 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0312_1487 :
    rowColumnCheck integerGrams directData pair0312 1487 = true :=
  row_decoded_column integerGrams directData pair0312 pair1487 1487 pair_query1487.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1487 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312 pair1487 4 54 27 56 0 0 0 0 0 pair_query0312.permutations pair_query1487.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0312 pair1487 312 1487 23 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1487 holo_map023 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 56
    54 34 1 4 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0198 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 27 54 53 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query1863 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 27 56 4 53 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3645 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 27 4 34 1 28 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1134 (by decide +kernel) )) scalar065_10)

theorem coefficient_0312_1738 :
    rowColumnCheck integerGrams directData pair0312 1738 = true :=
  row_decoded_column integerGrams directData pair0312 pair1738 1738 pair_query1738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1738 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312 pair1738 4 54 34 55 0 0 0 0 0 pair_query0312.permutations pair_query1738.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0312 pair1738 312 1738 23 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1738 holo_map023 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 55
    54 32 1 4 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0188 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 34 54 55 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query2332 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 34 55 4 55 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3652 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 34 4 32 1 38 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1534 (by decide +kernel) )) scalar065_10)

theorem coefficient_0312_1950 :
    rowColumnCheck integerGrams directData pair0312 1950 = true :=
  row_decoded_column integerGrams directData pair0312 pair1950 1950 pair_query1950.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1950 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312 pair1950 4 54 41 64 0 0 0 0 0 pair_query0312.permutations pair_query1950.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0312 pair1950 312 1950 23 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1950 holo_map023 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    64 54 1 1 4 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 41 54 22 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query2801 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 41 64 4 22 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3659 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 41 4 1 1 27 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0312_2019 :
    rowColumnCheck integerGrams directData pair0312 2019 = true :=
  row_decoded_column integerGrams directData pair0312 pair2019 2019 pair_query2019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair2019 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312 pair2019 4 54 44 61 0 0 0 0 0 pair_query0312.permutations pair_query2019.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0312 pair2019 312 2019 23 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0312 pair_query2019 holo_map023 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 44
    61 54 7 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query4141 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 44 54 16 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 61 4 16 1 27 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3662 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 61 44 4 7 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3679
    ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0313_0313 :
    rowColumnCheck integerGrams directData pair0313 313 = true :=
  row_decoded_column integerGrams directData pair0313 pair0313 313 pair_query0313.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair0313 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0313 pair0313 4 55 4 55 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0313.permutations
    pair_query0313.permutations (row_hnum_of_cached_queries integerGrams directData pair0313 pair0313 313 313 55 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0313
    pair_query0313 holo_map055 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 55 55 0 0 4 55 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0323 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 55 4 55 55 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0323 ordered_query0323 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 4 55 4 55 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3689 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    55 4 4 0 0 55 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3740 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3689 (by decide +kernel) )) scalar030_06)

theorem coefficient_0313_1186 :
    rowColumnCheck integerGrams directData pair0313 1186 = true :=
  row_decoded_column integerGrams directData pair0313 pair1186 1186 pair_query1186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1186 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313 pair1186 4 55 20 56 0 0 0 0 0 pair_query0313.permutations pair_query1186.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0313 pair1186 313 1186 55 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1186 holo_map055 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    56 55 2 1 4 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0198 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 20 55 53 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query1395 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 20 56 4 53 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3705 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 20 4 2 1 28 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1134 (by decide +kernel) )) scalar065_10)

theorem coefficient_0313_1316 :
    rowColumnCheck integerGrams directData pair0313 1316 = true :=
  row_decoded_column integerGrams directData pair0313 pair1316 1316 pair_query1316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1316 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313
    pair1316 4 55 23 51 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0313.permutations pair_query1316.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0313 pair1316 313 1316 55 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1316 holo_map055
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 51 55 38 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 23 55 17 1 4 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0319 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 51 4 17 1 18 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3708
    ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 23 4 38 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3736 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0313_1478 :
    rowColumnCheck integerGrams directData pair0313 1478 = true :=
  row_decoded_column integerGrams directData pair0313 pair1478 1478 pair_query1478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1478 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313
    pair1478 4 55 27 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0313.permutations pair_query1478.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0313 pair1478 313 1478 55 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1478 holo_map055
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 47 55 34 1 4 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0295 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47
    27 55 21 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0315 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 47 4 21 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3712
    ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 27 4 34 1 18 14 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3732 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0734 (by decide +kernel) )) scalar030_03)

theorem coefficient_0313_1523 :
    rowColumnCheck integerGrams directData pair0313 1523 = true :=
  row_decoded_column integerGrams directData pair0313 pair1523 1523 pair_query1523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1523 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313 pair1523 4 55 28 53 0 0 0 0 0 pair_query0313.permutations pair_query1523.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0313 pair1523 313 1523 55 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1523 holo_map055 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28 53
    55 98 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 53 28 55 85 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 53 4 85 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3713 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 28 4 98 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3738 ordered_query1880 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0313_1560 :
    rowColumnCheck integerGrams directData pair0313 1560 = true :=
  row_decoded_column integerGrams directData pair0313 pair1560 1560 pair_query1560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1560 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313 pair1560 4 55 29 52 0 0 0 0 0 pair_query0313.permutations pair_query1560.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0313 pair1560 313 1560 55 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1560 holo_map055 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29 52
    55 102 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 52 29 55 81 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 52 4 81 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3714 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 29 4 102 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3737 ordered_query1947
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0313_1737 :
    rowColumnCheck integerGrams directData pair0313 1737 = true :=
  row_decoded_column integerGrams directData pair0313 pair1737 1737 pair_query1737.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1737 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313 pair1737 4 55 34 54 0 0 0 0 0 pair_query0313.permutations pair_query1737.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0313 pair1737 313 1737 55 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1737 holo_map055 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34
    54 55 32 1 4 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0198 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 34 55 23 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query2333 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 34 54 4 23 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3719 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 34 4 32 1 28 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1134 (by decide +kernel) )) scalar065_10)

theorem coefficient_0313_1951 :
    rowColumnCheck integerGrams directData pair0313 1951 = true :=
  row_decoded_column integerGrams directData pair0313 pair1951 1951 pair_query1951.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1951 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313 pair1951 4 55 41 65 0 0 0 0 0 pair_query0313.permutations pair_query1951.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0313 pair1951 313 1951 55 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1951 holo_map055 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    65 55 1 1 4 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0198 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 41 55 54 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query2802 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 41 65 4 54 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3726 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 41 4 1 1 28 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1134 (by decide +kernel) )) scalar065_10)

theorem coefficient_0313_2041 :
    rowColumnCheck integerGrams directData pair0313 2041 = true :=
  row_decoded_column integerGrams directData pair0313 pair2041 2041 pair_query2041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair2041 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0313 pair2041 4 55 45 61 0 0 0 0 0 pair_query0313.permutations pair_query2041.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0313 pair2041 313 2041 55 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0313 pair_query2041 holo_map055 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 45
    61 55 39 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query4142 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 45 55 16 1 4 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 61 4 16 1 28 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 61 45 4 39 3 15 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3746
    ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0314_0314 :
    rowColumnCheck integerGrams directData pair0314 314 = true :=
  row_decoded_column integerGrams directData pair0314 pair0314 314 pair_query0314.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair0314 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0314 pair0314 4 56 4 56 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0314.permutations
    pair_query0314.permutations (row_hnum_of_cached_queries integerGrams directData pair0314 pair0314 314 314 53 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0314
    pair_query0314 holo_map053 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 56 56 0 0 4 56 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0324 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 56 4 56 53 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0324 ordered_query0324 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 4 56 4 53 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3756 ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 4 4 0 0 56 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3808 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3756 (by decide +kernel) )) scalar030_06)

theorem coefficient_0314_1185 :
    rowColumnCheck integerGrams directData pair0314 1185 = true :=
  row_decoded_column integerGrams directData pair0314 pair1185 1185 pair_query1185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1185 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314 pair1185 4 56 20 55 0 0 0 0 0 pair_query0314.permutations pair_query1185.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0314 pair1185 314 1185 53 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1185 holo_map053 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    55 56 2 1 4 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0188 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 20 56 55 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query1396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 20 55 4 55 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3772 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 20 4 2 1 38 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3807 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1534 (by decide +kernel) )) scalar065_10)

theorem coefficient_0314_1485 :
    rowColumnCheck integerGrams directData pair0314 1485 = true :=
  row_decoded_column integerGrams directData pair0314 pair1485 1485 pair_query1485.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1485 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314 pair1485 4 56 27 54 0 0 0 0 0 pair_query0314.permutations pair_query1485.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0314 pair1485 314 1485 53 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1485 holo_map053 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    54 56 34 1 4 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0188 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 27 56 23 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query1865 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 27 54 4 23 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3779 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 27 4 34 1 38 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1534 (by decide +kernel) )) scalar065_10)

theorem coefficient_0314_1596 :
    rowColumnCheck integerGrams directData pair0314 1596 = true :=
  row_decoded_column integerGrams directData pair0314 pair1596 1596 pair_query1596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1596 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314
    pair1596 4 56 30 51 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0314.permutations pair_query1596.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0314 pair1596 314 1596 53 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1596 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 51 56 36 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51
    30 56 17 1 4 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 51 4 17 1 19 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3782 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0774 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 51 30 4 36 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3803 ordered_query2014 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) )) scalar030_04)

theorem coefficient_0314_1730 :
    rowColumnCheck integerGrams directData pair0314 1730 = true :=
  row_decoded_column integerGrams directData pair0314 pair1730 1730 pair_query1730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1730 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314
    pair1730 4 56 34 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0314.permutations pair_query1730.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0314 pair1730 314 1730 53 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1730 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 47 56 32 1 4 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0302 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47
    34 56 21 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0315 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 47 4 21 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3786
    ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 34 4 32 1 18 14 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3799 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0734 (by decide +kernel) )) scalar030_03)

theorem coefficient_0314_1768 :
    rowColumnCheck integerGrams directData pair0314 1768 = true :=
  row_decoded_column integerGrams directData pair0314 pair1768 1768 pair_query1768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1768 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314 pair1768 4 56 35 53 0 0 0 0 0 pair_query0314.permutations pair_query1768.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0314 pair1768 314 1768 53 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1768 holo_map053 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 35 53
    56 96 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 35 56 85 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 53 4 85 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3787 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 53 35 4 96 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3805 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0314_1798 :
    rowColumnCheck integerGrams directData pair0314 1798 = true :=
  row_decoded_column integerGrams directData pair0314 pair1798 1798 pair_query1798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1798 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314 pair1798 4 56 36 52 0 0 0 0 0 pair_query0314.permutations pair_query1798.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0314 pair1798 314 1798 53 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1798 holo_map053 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 36 52
    56 100 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 36 56 81 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 52 4 81 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3788 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52 36 4 100 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3804 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0314_1952 :
    rowColumnCheck integerGrams directData pair0314 1952 = true :=
  row_decoded_column integerGrams directData pair0314 pair1952 1952 pair_query1952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1952 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314 pair1952 4 56 41 66 0 0 0 0 0 pair_query0314.permutations pair_query1952.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0314 pair1952 314 1952 53 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1952 holo_map053 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    66 56 1 1 4 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 41 56 52 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query2803 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 41 66 4 52 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3793 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 41 4 1 1 29 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1174 (by decide +kernel) )) scalar065_10)

theorem coefficient_0314_2062 :
    rowColumnCheck integerGrams directData pair0314 2062 = true :=
  row_decoded_column integerGrams directData pair0314 pair2062 2062 pair_query2062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair2062 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0314 pair2062 4 56 46 61 0 0 0 0 0 pair_query0314.permutations pair_query2062.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0314 pair2062 314 2062 53 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0314 pair_query2062 holo_map053 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 46
    61 56 37 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query4143 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 46 56 16 1 4 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 61 4 16 1 29 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 61 46 4 37 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3813 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0315_0061 :
    rowColumnCheck integerGrams directData pair0315 61 = true :=
  row_decoded_column integerGrams directData pair0315 pair0061 61 pair_query0061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0061 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0315 pair0061 4 57 0 61 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0315.permutations
    pair_query0061.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair0061 315 61 20 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query0061 holo_map020 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 61 57 4 1 10 19 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    61 0 57 16 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0329 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 61 4 16 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 61 0 4 4 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3880 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) )) scalar030_05)

theorem coefficient_0315_0315 :
    rowColumnCheck integerGrams directData pair0315 315 = true :=
  row_decoded_column integerGrams directData pair0315 pair0315 315 pair_query0315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0315 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0315
    pair0315 4 57 4 57 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0315.permutations pair_query0315.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0315 pair0315 315 315 20 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0315 holo_map020 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 57 57 0 0 4 57 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272
    ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0325 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 4 57 20 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0325 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 57 4 20 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3823
    ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 4 4 0 0 57 4 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3876 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3823 (by decide +kernel) )) scalar030_07)

theorem coefficient_0315_0378 :
    rowColumnCheck integerGrams directData pair0315 378 = true :=
  row_decoded_column integerGrams directData pair0315 pair0378 378 pair_query0378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0378 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0315 pair0378 4 57 5 58 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0315.permutations
    pair_query0378.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair0378 315 378 20 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query0378 holo_map020 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 58 57 8 1 1 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    58 5 57 28 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0326 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 58 4 28 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3824
    ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 5 4 8 1 9 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0371
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0315_0440 :
    rowColumnCheck integerGrams directData pair0315 440 = true :=
  row_decoded_column integerGrams directData pair0315 pair0440 440 pair_query0440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0440 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0315 pair0440 4 57 6 59 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0315.permutations
    pair_query0440.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair0440 315 440 20 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query0440 holo_map020 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 59 57 136 1 1 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0274 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    59 6 57 156 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0327 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 59 4 156 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3825
    ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 6 4 136 1 9 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0371
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0315_0501 :
    rowColumnCheck integerGrams directData pair0315 501 = true :=
  row_decoded_column integerGrams directData pair0315 pair0501 501 pair_query0501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0501 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0315 pair0501 4 57 7 60 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0315.permutations
    pair_query0501.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair0501 315 501 20 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query0501 holo_map020 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 60 57 128 1 1 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0275 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    60 7 57 148 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0328 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 60 4 148 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3826
    ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 7 4 128 1 9 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0371
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0315_0563 :
    rowColumnCheck integerGrams directData pair0315 563 = true :=
  row_decoded_column integerGrams directData pair0315 pair0563 563 pair_query0563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0563 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0315 pair0563 4 57 8 63 0 0 0 0 0 pair_query0315.permutations pair_query0563.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0315 pair0563 315 563 20 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0563 holo_map020 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 63
    57 64 1 30 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 8 57 84 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 63 4 84 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3827 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 8 4 64 1 9 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3882 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_0315_0788 :
    rowColumnCheck integerGrams directData pair0315 788 = true :=
  row_decoded_column integerGrams directData pair0315 pair0788 788 pair_query0788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0788 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0315 pair0788 4 57 12 62 0 0 0 0 0 pair_query0315.permutations pair_query0788.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0315 pair0788 315 788 20 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0788 holo_map020 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 62
    57 68 1 20 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0819 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 12 57 80 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 62 4 80 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3831 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 12 4 68 1 9 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3881 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0390 (by decide +kernel) )) scalar065_10)

theorem coefficient_0315_1194 :
    rowColumnCheck integerGrams directData pair0315 1194 = true :=
  row_decoded_column integerGrams directData pair0315 pair1194 1194 pair_query1194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1194 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0315 pair1194 4 57 20 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0315.permutations
    pair_query1194.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair1194 315 1194 20 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query1194 holo_map020 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 64 57 2 1 4 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0288 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 64 20 57 22 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0332 ordered_query1397 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 20 64 4 22 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3839 ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 64 20 4 2 1 9 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3883 ordered_query1344 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0374 (by decide +kernel) )) scalar063_03)

theorem coefficient_0315_1496 :
    rowColumnCheck integerGrams directData pair0315 1496 = true :=
  row_decoded_column integerGrams directData pair0315 pair1496 1496 pair_query1496.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1496 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0315 pair1496 4 57 27 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0315.permutations
    pair_query1496.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair1496 315 1496 20 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query1496 holo_map020 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 65 57 34 1 4 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0295 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 65 27 57 54 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0333 ordered_query1866 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 27 65 4 54 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3846 ordered_query4359 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 65 27 4 34 1 9 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3884 ordered_query1813 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0374 (by decide +kernel) )) scalar063_03)

theorem coefficient_0315_1749 :
    rowColumnCheck integerGrams directData pair0315 1749 = true :=
  row_decoded_column integerGrams directData pair0315 pair1749 1749 pair_query1749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1749 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0315 pair1749 4 57 34 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0315.permutations
    pair_query1749.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair1749 315 1749 20 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query1749 holo_map020 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 66 57 32 1 4 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0302 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 66 34 57 52 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0334 ordered_query2335 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 34 66 4 52 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3853 ordered_query4426 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 34 4 32 1 9 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3885 ordered_query2282 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0374 (by decide +kernel) )) scalar063_03)

theorem coefficient_0315_1827 :
    rowColumnCheck integerGrams directData pair0315 1827 = true :=
  row_decoded_column integerGrams directData pair0315 pair1827 1827 pair_query1827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0315 pair1827 4 57 37 51 0 0 0 0 0 pair_query0315.permutations pair_query1827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0315 pair1827 315 1827 20 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1827 holo_map020 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 51 57 5 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 37 57 17 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 51 4 17 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3856 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 37 4 5 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3870 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0315_1933 :
    rowColumnCheck integerGrams directData pair0315 1933 = true :=
  row_decoded_column integerGrams directData pair0315 pair1933 1933 pair_query1933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0315 pair1933 4 57 41 47 0 0 0 0 0 pair_query0315.permutations pair_query1933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0315 pair1933 315 1933 20 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1933 holo_map020 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 47 57 1 1 4 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 47 41 57 21 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 47 4 21 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 41 4 1 1 30 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3866 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0315_1964 :
    rowColumnCheck integerGrams directData pair0315 1964 = true :=
  row_decoded_column integerGrams directData pair0315 pair1964 1964 pair_query1964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1964 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0315 pair1964 4 57 42 53 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0315.permutations
    pair_query1964.permutations (row_hnum_of_cached_queries integerGrams directData pair0315 pair1964 315 1964 20 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0315
    pair_query1964 holo_map020 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 42 53 57 65 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0310 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    53 42 57 85 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0321 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 53 4 85 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3861 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    53 42 4 65 2 24 18 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3872 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) )) scalar056_12)

theorem coefficient_0315_1987 :
    rowColumnCheck integerGrams directData pair0315 1987 = true :=
  row_decoded_column integerGrams directData pair0315 pair1987 1987 pair_query1987.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1987 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0315
    pair1987 4 57 43 52 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0315.permutations pair_query1987.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0315 pair1987 315 1987 20 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1987 holo_map020
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 43 52 57 69 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0311 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 52 43 57 81 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0320 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 52 4 81 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3862 ordered_query3488
    mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 43 4 69 2 24 19 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3871 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )) scalar056_00)

theorem coefficient_0316_0127 :
    rowColumnCheck integerGrams directData pair0316 127 = true :=
  row_decoded_column integerGrams directData pair0316 pair0127 127 pair_query0127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0127 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316
    pair0127 4 58 1 61 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0316.permutations pair_query0127.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0316 pair0127 316 127 28 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0127 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 61 58 12 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 1 58 16 1 4 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0329 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 61 4 16 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3887
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 1 4 12 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3947 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0316_0316 :
    rowColumnCheck integerGrams directData pair0316 316 = true :=
  row_decoded_column integerGrams directData pair0316 pair0316 316 pair_query0316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0316 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0316 pair0316 4 58 4 58 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0316.permutations
    pair_query0316.permutations (row_hnum_of_cached_queries integerGrams directData pair0316 pair0316 316 316 28 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0316
    pair_query0316 holo_map028 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 58 58 0 0 4 58 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0326 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 58 4 58 28 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0326 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 58 4 28 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3890 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    58 4 4 0 0 58 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3944 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3890 (by decide +kernel) )) scalar030_06)

theorem coefficient_0316_0377 :
    rowColumnCheck integerGrams directData pair0316 377 = true :=
  row_decoded_column integerGrams directData pair0316 pair0377 377 pair_query0377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0377 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316
    pair0377 4 58 5 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0316.permutations pair_query0377.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0316 pair0377 316 377 28 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0377 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 57 58 8 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0273
    ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 5 58 20 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0325 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 57 4 20 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3891
    ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 5 4 8 1 19 11 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3943 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0316_0441 :
    rowColumnCheck integerGrams directData pair0316 441 = true :=
  row_decoded_column integerGrams directData pair0316 pair0441 441 pair_query0441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0441 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316 pair0441 4 58 6 60 0 0 0 0 0 pair_query0316.permutations pair_query0441.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0316 pair0441 316 441 28 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0441 holo_map028 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 60
    58 136 1 1 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 6 58 148 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 60 4 148 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3892 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 6 4 136 1 29 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0316_0500 :
    rowColumnCheck integerGrams directData pair0316 500 = true :=
  row_decoded_column integerGrams directData pair0316 pair0500 500 pair_query0500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316 pair0500 4 58 7 59 0 0 0 0 0 pair_query0316.permutations pair_query0500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0316 pair0500 316 500 28 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0500 holo_map028 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 59
    58 128 1 1 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 7 58 156 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 59 4 156 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3893 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 7 4 128 1 39 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3945 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0316_0621 :
    rowColumnCheck integerGrams directData pair0316 621 = true :=
  row_decoded_column integerGrams directData pair0316 pair0621 621 pair_query0621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0621 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316 pair0621 4 58 9 63 0 0 0 0 0 pair_query0316.permutations pair_query0621.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0316 pair0621 316 621 28 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0621 holo_map028 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 63
    58 72 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 9 58 84 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 63 4 84 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3895 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 9 4 72 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3949 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0316_0842 :
    rowColumnCheck integerGrams directData pair0316 842 = true :=
  row_decoded_column integerGrams directData pair0316 pair0842 842 pair_query0842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0842 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316 pair0842 4 58 13 62 0 0 0 0 0 pair_query0316.permutations pair_query0842.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0316 pair0842 316 842 28 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0842 holo_map028 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 62
    58 76 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 13 58 80 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 62 4 80 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3899 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 13 4 76 2 7 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3948 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0316_1856 :
    rowColumnCheck integerGrams directData pair0316 1856 = true :=
  row_decoded_column integerGrams directData pair0316 pair1856 1856 pair_query1856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair1856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316 pair1856 4 58 38 51 0 0 0 0 0 pair_query0316.permutations pair_query1856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0316 pair1856 316 1856 28 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0316 pair_query1856 holo_map028 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 38
    51 58 13 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 51 38 58 17 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 51 4 17 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query3421 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 51 38 4 13 3 16 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3937
    ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0316_1934 :
    rowColumnCheck integerGrams directData pair0316 1934 = true :=
  row_decoded_column integerGrams directData pair0316 pair1934 1934 pair_query1934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair1934 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0316 pair1934 4 58 41 48 0 0 0 0 0 pair_query0316.permutations pair_query1934.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0316 pair1934 316 1934 28 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0316 pair_query1934 holo_map028 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    48 58 1 1 4 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0181 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 48 41 58 29 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 48 4 29 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3927 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 41 4 1 1 31 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3934 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) )) scalar065_10)

theorem coefficient_0317_0192 :
    rowColumnCheck integerGrams directData pair0317 192 = true :=
  row_decoded_column integerGrams directData pair0317 pair0192 192 pair_query0192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0192 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317
    pair0192 4 59 2 61 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0317.permutations pair_query0192.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0317 pair0192 317 192 156 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0192 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 61 59 140 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 2 59 16 1 4 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0329 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 61 4 16 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3955
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 2 4 140 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4014 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0317_0317 :
    rowColumnCheck integerGrams directData pair0317 317 = true :=
  row_decoded_column integerGrams directData pair0317 pair0317 317 pair_query0317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0317 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0317 pair0317 4 59 4 59 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0317.permutations
    pair_query0317.permutations (row_hnum_of_cached_queries integerGrams directData pair0317 pair0317 317 317 156 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0317
    pair_query0317 holo_map156 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 59 59 0 0 4 59 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0327 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 59 4 59 156 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0327 ordered_query0327 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 4 59 4 156 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3957 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    59 4 4 0 0 59 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4012 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3957 (by decide +kernel) )) scalar030_06)

theorem coefficient_0317_0380 :
    rowColumnCheck integerGrams directData pair0317 380 = true :=
  row_decoded_column integerGrams directData pair0317 pair0380 380 pair_query0380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0380 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317 pair0380 4 59 5 60 0 0 0 0 0 pair_query0317.permutations pair_query0380.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0317 pair0380 317 380 156 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0380 holo_map156 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    60 59 8 1 1 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 60 5 59 148 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query0394 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 5 60 4 148 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3958 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 5 4 8 1 29 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0317_0438 :
    rowColumnCheck integerGrams directData pair0317 438 = true :=
  row_decoded_column integerGrams directData pair0317 pair0438 438 pair_query0438.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0438 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317
    pair0438 4 59 6 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0317.permutations pair_query0438.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0317 pair0438 317 438 156 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0438 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 57 59 136 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0274 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 6 59 20 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0325 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 57 4 20 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3959
    ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 6 4 136 1 19 11 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4010 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0317_0499 :
    rowColumnCheck integerGrams directData pair0317 499 = true :=
  row_decoded_column integerGrams directData pair0317 pair0499 499 pair_query0499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317 pair0499 4 59 7 58 0 0 0 0 0 pair_query0317.permutations pair_query0499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0317 pair0499 317 499 156 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0499 holo_map156 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7
    58 59 128 1 1 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 7 59 28 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query0528 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 7 58 4 28 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3960 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 7 4 128 1 29 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4011 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0317_0678 :
    rowColumnCheck integerGrams directData pair0317 678 = true :=
  row_decoded_column integerGrams directData pair0317 pair0678 678 pair_query0678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0678 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317 pair0678 4 59 10 63 0 0 0 0 0 pair_query0317.permutations pair_query0678.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0317 pair0678 317 678 156 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0678 holo_map156 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 63
    59 200 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 10 59 84 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 63 4 84 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3963 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 10 4 200 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4016 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0317_0895 :
    rowColumnCheck integerGrams directData pair0317 895 = true :=
  row_decoded_column integerGrams directData pair0317 pair0895 895 pair_query0895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0895 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317 pair0895 4 59 14 62 0 0 0 0 0 pair_query0317.permutations pair_query0895.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0317 pair0895 317 895 156 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0895 holo_map156 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 62
    59 204 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 14 59 80 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 62 4 80 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3967 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 14 4 204 2 7 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4015 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0317_1884 :
    rowColumnCheck integerGrams directData pair0317 1884 = true :=
  row_decoded_column integerGrams directData pair0317 pair1884 1884 pair_query1884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair1884 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317 pair1884 4 59 39 51 0 0 0 0 0 pair_query0317.permutations pair_query1884.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0317 pair1884 317 1884 156 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0317 pair_query1884 holo_map156 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 51 59 141 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query3476 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 39 59 17 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 51 4 17 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 51 39 4 141 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4004 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0317_1935 :
    rowColumnCheck integerGrams directData pair0317 1935 = true :=
  row_decoded_column integerGrams directData pair0317 pair1935 1935 pair_query1935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair1935 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0317 pair1935 4 59 41 49 0 0 0 0 0 pair_query0317.permutations pair_query1935.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0317 pair1935 317 1935 156 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0317 pair_query1935 holo_map156 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 49 59 1 1 4 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 49 41 59 157 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 49 4 157 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3994 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 41 4 1 1 32 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4002 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )) scalar065_10)

theorem coefficient_0318_0256 :
    rowColumnCheck integerGrams directData pair0318 256 = true :=
  row_decoded_column integerGrams directData pair0318 pair0256 256 pair_query0256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0256 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318
    pair0256 4 60 3 61 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0318.permutations pair_query0256.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0318 pair0256 318 256 148 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0256 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 61 60 132 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 3 60 16 1 4 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0329 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 61 4 16 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4023
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 3 4 132 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4081 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0318_0318 :
    rowColumnCheck integerGrams directData pair0318 318 = true :=
  row_decoded_column integerGrams directData pair0318 pair0318 318 pair_query0318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0318 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0318 pair0318 4 60 4 60 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0318.permutations
    pair_query0318.permutations (row_hnum_of_cached_queries integerGrams directData pair0318 pair0318 318 318 148 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0318
    pair_query0318 holo_map148 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 60 60 0 0 4 60 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0328 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 60 4 60 148 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0328 ordered_query0328 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 4 60 4 148 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4024 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    60 4 4 0 0 60 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4080 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4024 (by decide +kernel) )) scalar030_06)

theorem coefficient_0318_0379 :
    rowColumnCheck integerGrams directData pair0318 379 = true :=
  row_decoded_column integerGrams directData pair0318 pair0379 379 pair_query0379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318 pair0379 4 60 5 59 0 0 0 0 0 pair_query0318.permutations pair_query0379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0318 pair0379 318 379 148 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0379 holo_map148 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    59 60 8 1 1 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 59 5 60 156 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query0395 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 5 59 4 156 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4025 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 5 4 8 1 39 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0318_0439 :
    rowColumnCheck integerGrams directData pair0318 439 = true :=
  row_decoded_column integerGrams directData pair0318 pair0439 439 pair_query0439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0439 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318 pair0439 4 60 6 58 0 0 0 0 0 pair_query0318.permutations pair_query0439.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0318 pair0439 318 439 148 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0439 holo_map148 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6
    58 60 136 1 1 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 6 60 28 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query0462 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 6 58 4 28 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4026 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 6 4 136 1 39 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4078 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0318_0498 :
    rowColumnCheck integerGrams directData pair0318 498 = true :=
  row_decoded_column integerGrams directData pair0318 pair0498 498 pair_query0498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0498 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318
    pair0498 4 60 7 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0318.permutations pair_query0498.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0318 pair0498 318 498 148 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0498 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 57 60 128 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0275 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 7 60 20 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0325 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 57 4 20 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4027
    ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 7 4 128 1 19 11 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4077 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0318_0734 :
    rowColumnCheck integerGrams directData pair0318 734 = true :=
  row_decoded_column integerGrams directData pair0318 pair0734 734 pair_query0734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0734 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318 pair0734 4 60 11 63 0 0 0 0 0 pair_query0318.permutations pair_query0734.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0318 pair0734 318 734 148 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0734 holo_map148 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 63
    60 192 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 11 60 84 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 63 4 84 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4031 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 11 4 192 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4083 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0318_0947 :
    rowColumnCheck integerGrams directData pair0318 947 = true :=
  row_decoded_column integerGrams directData pair0318 pair0947 947 pair_query0947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318 pair0947 4 60 15 62 0 0 0 0 0 pair_query0318.permutations pair_query0947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0318 pair0947 318 947 148 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0947 holo_map148 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 62
    60 196 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 15 60 80 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 62 4 80 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4035 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 15 4 196 2 7 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4082 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0318_1911 :
    rowColumnCheck integerGrams directData pair0318 1911 = true :=
  row_decoded_column integerGrams directData pair0318 pair1911 1911 pair_query1911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair1911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318 pair1911 4 60 40 51 0 0 0 0 0 pair_query0318.permutations pair_query1911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0318 pair1911 318 1911 148 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0318 pair_query1911 holo_map148 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 51 60 133 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query3477 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 40 60 17 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 51 4 17 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 51 40 4 133 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4071 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0318_1936 :
    rowColumnCheck integerGrams directData pair0318 1936 = true :=
  row_decoded_column integerGrams directData pair0318 pair1936 1936 pair_query1936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair1936 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0318 pair1936 4 60 41 50 0 0 0 0 0 pair_query0318.permutations pair_query1936.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0318 pair1936 318 1936 148 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0318 pair_query1936 holo_map148 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 50 60 1 1 4 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 50 41 60 149 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 50 4 149 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4061 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 41 4 1 1 33 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4070 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_0057 :
    rowColumnCheck integerGrams directData pair0319 57 = true :=
  row_decoded_column integerGrams directData pair0319 pair0057 57 pair_query0057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0057 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0319 pair0057 4 61 0 57 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0319.permutations
    pair_query0057.permutations (row_hnum_of_cached_queries integerGrams directData pair0319 pair0057 319 57 16 1 4 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0319
    pair_query0057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 57 61 4 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    57 0 61 20 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0325 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 57 4 20 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query4087 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 57 0 4 4 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4144 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_0319_0124 :
    rowColumnCheck integerGrams directData pair0319 124 = true :=
  row_decoded_column integerGrams directData pair0319 pair0124 124 pair_query0124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0124 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319
    pair0124 4 61 1 58 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0319.permutations pair_query0124.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0319 pair0124 319 124 16 1 4 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0124 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 58 61 12 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 58 1 61 28 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0326 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 61 1 58 4 28 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4088 ordered_query3890 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 1 4 12 2 16 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4145 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_0319_0190 :
    rowColumnCheck integerGrams directData pair0319 190 = true :=
  row_decoded_column integerGrams directData pair0319 pair0190 190 pair_query0190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0190 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319
    pair0190 4 61 2 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0319.permutations pair_query0190.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0319 pair0190 319 190 16 1 4 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0190 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 59 61 140 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 59 2 61 156 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0327 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 61 2 59 4 156 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4089 ordered_query3957 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 2 4 140 2 16 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4146 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_0319_0255 :
    rowColumnCheck integerGrams directData pair0319 255 = true :=
  row_decoded_column integerGrams directData pair0319 pair0255 255 pair_query0255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0255 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319
    pair0255 4 61 3 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0319.permutations pair_query0255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0319 pair0255 319 255 16 1 4 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0255 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 60 61 132 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 60 3 61 148 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0328 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 61 3 60 4 148 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4090 ordered_query4024 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 3 4 132 2 16 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4147 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_0319_0319 :
    rowColumnCheck integerGrams directData pair0319 319 = true :=
  row_decoded_column integerGrams directData pair0319 pair0319 319 pair_query0319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0319 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0319 pair0319 4 61 4 61 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0319.permutations
    pair_query0319.permutations (row_hnum_of_cached_queries integerGrams directData pair0319 pair0319 319 319 16 1 4 4 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0319
    pair_query0319 holo_map016 holo_dim1 holo_nums1 entry_holo1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 61 61 0 0 4 61 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0329 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 4 61 16 1 4 4 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0329 ordered_query0329 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 61 4 16 1 14 14 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query4091 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 61 4 4 0 0 61 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4148 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4091 (by decide +kernel) )) scalar057_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
