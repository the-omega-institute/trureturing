/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch003.coefficient_0335_1875
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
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

theorem coefficient_0335_1875 :
    rowColumnCheck integerGrams directData pair0335 1875 = true :=
  row_decoded_column integerGrams directData pair0335 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1875 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair1875 5 15 39 42 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0335.permutations
    pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair1875 335 1875 204 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 42 15 133 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0374 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    42 39 15 73 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0377 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 42 5 73 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1044
    ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 39 5 133 3 6 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1047 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0335_2110 :
    rowColumnCheck integerGrams directData pair0335 2110 = true :=
  row_decoded_column integerGrams directData pair0335 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair2110 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair2110 5 15 49 52 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0335.permutations
    pair_query2110.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair2110 335 2110 204 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query2110 holo_map204 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 52 15 149 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0384 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    52 49 15 89 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0387 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 52 5 89 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1054
    ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 49 5 149 3 6 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1057 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0335_2245 :
    rowColumnCheck integerGrams directData pair0335 2245 = true :=
  row_decoded_column integerGrams directData pair0335 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair2245 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0335 pair2245 5 15 59 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0335.permutations
    pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData pair0335 pair2245 335 2245 204 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0335
    pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 59 62 15 148 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0394 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    62 59 15 88 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0397 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 62 5 88 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1064
    ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 59 5 148 3 6 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1067 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0336_0086 :
    rowColumnCheck integerGrams directData pair0336 86 = true :=
  row_decoded_column integerGrams directData pair0336 pair0086 86 pair_query0086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0086 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336
    pair0086 5 16 1 20 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0336.permutations pair_query0086.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0336 pair0086 336 86 14 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0086 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 20 16 4 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0336 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 1 16 10 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0355 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 1 20 5 10 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1073 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 1 5 4 1 4 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0161 (by decide +kernel) )) scalar036_02)

theorem coefficient_0336_0275 :
    rowColumnCheck integerGrams directData pair0336 275 = true :=
  row_decoded_column integerGrams directData pair0336 pair0275 275 pair_query0275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0275 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336
    pair0275 5 16 4 17 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0336.permutations pair_query0275.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0336 pair0275 336 275 14 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0275 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 17 16 8 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0339 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 4 16 6 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0352 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 4 17 5 6 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1076 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 4 5 8 1 4 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0161 (by decide +kernel) )) scalar036_02)

theorem coefficient_0336_0336 :
    rowColumnCheck integerGrams directData pair0336 336 = true :=
  row_decoded_column integerGrams directData pair0336 pair0336 336 pair_query0336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0336 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0336 pair0336 5 16 5 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0336.permutations
    pair_query0336.permutations (row_hnum_of_cached_queries integerGrams directData pair0336 pair0336 336 336 14 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0336
    pair_query0336 holo_map014 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 16 16 0 0 5 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0351 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 16 5 16 14 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0351 ordered_query0351 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 5 16 5 14 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1077 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 5 5 0 0 16 5 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1077 (by decide +kernel) )) scalar036_03)

theorem coefficient_0336_0400 :
    rowColumnCheck integerGrams directData pair0336 400 = true :=
  row_decoded_column integerGrams directData pair0336 pair0400 400 pair_query0400.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0400 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336 pair0400 5 16 6 19 0 0 0 0 0 pair_query0336.permutations pair_query0400.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0336 pair0400 336 400 14 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0400 holo_map014 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 19
    16 128 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 19 6 16 142 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0354 ordered_query0418 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 6 19 5 142 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1078 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 6 5 128 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_0336_0459 :
    rowColumnCheck integerGrams directData pair0336 459 = true :=
  row_decoded_column integerGrams directData pair0336 pair0459 459 pair_query0459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336 pair0459 5 16 7 18 0 0 0 0 0 pair_query0336.permutations pair_query0459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0336 pair0459 336 459 14 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0459 holo_map014 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 18
    16 136 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 18 7 16 134 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0353 ordered_query0485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 7 18 5 134 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1079 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 7 5 136 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )) scalar065_10)

theorem coefficient_0336_0580 :
    rowColumnCheck integerGrams directData pair0336 580 = true :=
  row_decoded_column integerGrams directData pair0336 pair0580 580 pair_query0580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336 pair0580 5 16 9 22 0 0 0 0 0 pair_query0336.permutations pair_query0580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0336 pair0580 336 580 14 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0580 holo_map014 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 22
    16 64 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 22 9 16 78 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0357 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 22 5 78 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1081 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 9 5 64 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_0336_0801 :
    rowColumnCheck integerGrams directData pair0336 801 = true :=
  row_decoded_column integerGrams directData pair0336 pair0801 801 pair_query0801.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0801 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336 pair0801 5 16 13 21 0 0 0 0 0 pair_query0336.permutations pair_query0801.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0336 pair0801 336 801 14 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0801 holo_map014 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 21
    16 68 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 21 13 16 74 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0356 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 13 21 5 74 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1085 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 13 5 68 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )) scalar065_10)

theorem coefficient_0336_1342 :
    rowColumnCheck integerGrams directData pair0336 1342 = true :=
  row_decoded_column integerGrams directData pair0336 pair1342 1342 pair_query1342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair1342 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336 pair1342 5 16 24 34 0 0 0 0 0 pair_query0336.permutations pair_query1342.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0336 pair1342 336 1342 14 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0336 pair_query1342 holo_map014 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 34
    16 38 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query2294 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 34 24 16 40 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query1624 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 24 34 5 40 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1096 ordered_query2283 First066Data.first066_mixed_map040
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 34 24 5 38 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query1106 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0336_1462 :
    rowColumnCheck integerGrams directData pair0336 1462 = true :=
  row_decoded_column integerGrams directData pair0336 pair1462 1462 pair_query1462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair1462 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0336 pair1462 5 16 27 31 0 0 0 0 0 pair_query0336.permutations pair_query1462.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0336 pair1462 336 1462 14 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0336 pair_query1462 holo_map014 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 31
    16 42 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 31 27 16 36 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query1825 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 27 31 5 36 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1099 ordered_query2082 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 31 27 5 42 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query1103 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0337_0020 :
    rowColumnCheck integerGrams directData pair0337 20 = true :=
  row_decoded_column integerGrams directData pair0337 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0020 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0337 pair0020 5 17 0 20 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0337.permutations
    pair_query0020.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair0020 337 20 6 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query0020 holo_map006 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 20 17 12 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    20 0 17 10 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0355 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 20 5 10 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1139
    ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 0 5 12 2 2 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1159 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0337_0274 :
    rowColumnCheck integerGrams directData pair0337 274 = true :=
  row_decoded_column integerGrams directData pair0337 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0274 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0337 pair0274 5 17 4 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0337.permutations
    pair_query0274.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair0274 337 274 6 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query0274 holo_map006 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 16 17 8 1 11 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0339 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 4 17 14 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0351 ordered_query0285 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 4 16 5 14 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1143
    ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 4 5 8 1 14 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0561
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0337_0337 :
    rowColumnCheck integerGrams directData pair0337 337 = true :=
  row_decoded_column integerGrams directData pair0337 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0337 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0337
    pair0337 5 17 5 17 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0337.permutations pair_query0337.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0337 pair0337 337 337 6 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0337 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 17 17 0 0 5 17 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 5 17 6 2 2 2 28 1 1
    17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0352 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5 17 5 6 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1144 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 5 5 0 0 17 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1156 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1144 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0337_0399 :
    rowColumnCheck integerGrams directData pair0337 399 = true :=
  row_decoded_column integerGrams directData pair0337 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0399 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0337 pair0399 5 17 6 18 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0337.permutations
    pair_query0399.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair0399 337 399 6 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query0399 holo_map006 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 18 17 128 1 31 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0341 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 18 6 17 134 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0353 ordered_query0419 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 18 5 134 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1145 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 18 6 5 128 1 34 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1157 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1381 (by decide +kernel) )) scalar063_00)

theorem coefficient_0337_0460 :
    rowColumnCheck integerGrams directData pair0337 460 = true :=
  row_decoded_column integerGrams directData pair0337 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0460 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0337 pair0460 5 17 7 19 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0337.permutations
    pair_query0460.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair0460 337 460 6 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query0460 holo_map006 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 19 17 136 1 21 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0342 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0874 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 19 7 17 142 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0354 ordered_query0486 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 19 5 142 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1146 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 19 7 5 136 1 24 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1158 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0991 (by decide +kernel) )) scalar063_00)

theorem coefficient_0337_0522 :
    rowColumnCheck integerGrams directData pair0337 522 = true :=
  row_decoded_column integerGrams directData pair0337 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0522 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0337 pair0522 5 17 8 22 0 0 0 0 0 pair_query0337.permutations pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0337 pair0522 337 522 6 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 22
    17 72 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 22 8 17 78 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0357 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 8 22 5 78 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 8 5 72 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )) scalar065_10)

theorem coefficient_0337_0747 :
    rowColumnCheck integerGrams directData pair0337 747 = true :=
  row_decoded_column integerGrams directData pair0337 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0747 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0337 pair0747 5 17 12 21 0 0 0 0 0 pair_query0337.permutations pair_query0747.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0337 pair0747 337 747 6 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0747 holo_map006 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 21
    17 76 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 21 12 17 74 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0356 ordered_query0821 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 12 21 5 74 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1151 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 12 5 76 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0337_1299 :
    rowColumnCheck integerGrams directData pair0337 1299 = true :=
  row_decoded_column integerGrams directData pair0337 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0337 pair1299 5 17 23 34 0 0 0 0 0 pair_query0337.permutations pair_query1299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0337 pair1299 337 1299 6 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1299 holo_map006 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 23
    34 17 46 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 34 23 17 40 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 23 34 5 40 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 34 23 5 46 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1173 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0337_1461 :
    rowColumnCheck integerGrams directData pair0337 1461 = true :=
  row_decoded_column integerGrams directData pair0337 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1461 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0337 pair1461 5 17 27 30 0 0 0 0 0 pair_query0337.permutations pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0337 pair1461 337 1461 6 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27
    30 17 42 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 27 17 44 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 27 30 5 44 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1166 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 30 27 5 42 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query1814 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0337_1506 :
    rowColumnCheck integerGrams directData pair0337 1506 = true :=
  row_decoded_column integerGrams directData pair0337 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1506 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0337 pair1506 5 17 28 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0337.permutations
    pair_query1506.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair1506 337 1506 6 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query1506 holo_map006 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 36 17 106 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0363 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 28 17 108 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0371 ordered_query1893 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 36 5 108 3 16 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1167 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 36 28 5 106 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1175 ordered_query1881 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0337_1543 :
    rowColumnCheck integerGrams directData pair0337 1543 = true :=
  row_decoded_column integerGrams directData pair0337 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1543 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0337
    pair1543 5 17 29 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0337.permutations pair_query1543.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0337 pair1543 337 1543 6 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1543 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 35 17 110 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0364 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 35 29 17 104 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0370 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29 35 5 104 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1168 ordered_query2350
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 35 29 5 110 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1174 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0337_1930 :
    rowColumnCheck integerGrams directData pair0337 1930 = true :=
  row_decoded_column integerGrams directData pair0337 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1930 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0337 pair1930 5 17 41 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0337.permutations
    pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair1930 337 1930 6 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 44 17 9 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0376 ordered_query2965 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    44 41 17 15 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0379 ordered_query2764 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 41 44 5 15 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1180
    ordered_query2953 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 41 5 9 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1183 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0337_2145 :
    rowColumnCheck integerGrams directData pair0337 2145 = true :=
  row_decoded_column integerGrams directData pair0337 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair2145 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0337 pair2145 5 17 51 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0337.permutations
    pair_query2145.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair2145 337 2145 6 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query2145 holo_map006 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 54 17 25 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0386 ordered_query3635 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    54 51 17 31 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0389 ordered_query3434 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 51 54 5 31 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1190
    ordered_query3623 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 51 5 25 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1193 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0337_2260 :
    rowColumnCheck integerGrams directData pair0337 2260 = true :=
  row_decoded_column integerGrams directData pair0337 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair2260 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0337 pair2260 5 17 61 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0337.permutations
    pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData pair0337 pair2260 337 2260 6 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0337
    pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 64 17 24 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0396 ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 64 61 17 30 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0399 ordered_query4104 mixed_map030 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 61 64 5 30 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1200 ordered_query4293 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    64 61 5 24 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1203 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0338_0215 :
    rowColumnCheck integerGrams directData pair0338 215 = true :=
  row_decoded_column integerGrams directData pair0338 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0215 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338 pair0215 5 18 3 20 0 0 0 0 0 pair_query0338.permutations pair_query0215.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0338 pair0215 338 215 134 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0215 holo_map134 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    20 18 140 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 20 3 18 10 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 20 5 10 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 3 5 140 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) )) scalar065_10)

theorem coefficient_0338_0277 :
    rowColumnCheck integerGrams directData pair0338 277 = true :=
  row_decoded_column integerGrams directData pair0338 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0277 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338 pair0277 5 18 4 19 0 0 0 0 0 pair_query0338.permutations pair_query0277.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0338 pair0277 338 277 134 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0277 holo_map134 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    19 18 8 1 11 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 19 4 18 142 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0354 ordered_query0286 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 4 19 5 142 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1210 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 4 5 8 1 24 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) )) scalar065_10)

theorem coefficient_0338_0338 :
    rowColumnCheck integerGrams directData pair0338 338 = true :=
  row_decoded_column integerGrams directData pair0338 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0338 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338
    pair0338 5 18 5 18 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0338.permutations pair_query0338.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0338 pair0338 338 338 134 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0338 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 18 18 0 0 5 18 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0353 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 5
    18 134 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0353 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 18 5 134 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1211
    ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 5 5 0 0 18 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1224 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1211 (by decide +kernel) )) scalar056_13)

theorem coefficient_0338_0398 :
    rowColumnCheck integerGrams directData pair0338 398 = true :=
  row_decoded_column integerGrams directData pair0338 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0398 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338
    pair0398 5 18 6 17 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0338.permutations pair_query0398.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0338 pair0398 338 398 134 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0398
    holo_map134 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 17 18 128 1 31 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 6 18 6 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0352 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 6 17 5 6 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1212
    ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 6 5 128 1 24 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0981
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0338_0457 :
    rowColumnCheck integerGrams directData pair0338 457 = true :=
  row_decoded_column integerGrams directData pair0338 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0457 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338 pair0457 5 18 7 16 0 0 0 0 0 pair_query0338.permutations pair_query0457.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0338 pair0457 338 457 134 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0457 holo_map134 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7
    16 18 136 1 21 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0844 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 16 7 18 14 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 16 5 14 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1213 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 7 5 136 1 14 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_0338_0693 :
    rowColumnCheck integerGrams directData pair0338 693 = true :=
  row_decoded_column integerGrams directData pair0338 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0693 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338
    pair0693 5 18 11 22 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0338.permutations pair_query0693.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0338 pair0693 338 693 134 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0693 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 22 18 200 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 11 18 78 3 5 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0357 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 22 5 78 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1217 ordered_query1479
    mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 11 5 200 2 2 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) )) scalar056_06)

theorem coefficient_0338_0906 :
    rowColumnCheck integerGrams directData pair0338 906 = true :=
  row_decoded_column integerGrams directData pair0338 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0906 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0338 pair0906 5 18 15 21 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0338.permutations
    pair_query0906.permutations (row_hnum_of_cached_queries integerGrams directData pair0338 pair0906 338 906 134 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0338
    pair_query0906 holo_map134 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 21 18 204 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    21 15 18 74 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0356 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 21 5 74 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1221
    ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 15 5 204 2 2 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1227 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0338_1425 :
    rowColumnCheck integerGrams directData pair0338 1425 = true :=
  row_decoded_column integerGrams directData pair0338 pair1425 1425 pair_query1425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair1425 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0338 pair1425 5 18 26 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0338.permutations
    pair_query1425.permutations (row_hnum_of_cached_queries integerGrams directData pair0338 pair1425 338 1425 134 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0338
    pair_query1425 holo_map134 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 34 18 174 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0361 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 34 26 18 40 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0369 ordered_query1760
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26 34 5 40 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1232 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 34 26 5 174 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1240 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0338_1464 :
    rowColumnCheck integerGrams directData pair0338 1464 = true :=
  row_decoded_column integerGrams directData pair0338 pair1464 1464 pair_query1464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair1464 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0338
    pair1464 5 18 27 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0338.permutations pair_query1464.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0338 pair1464 338 1464 134 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0338 pair_query1464 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 33 18 42 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0362 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 27 18 172 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0368 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 27 33 5 172 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1233 ordered_query2216
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 33 27 5 42 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1239 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0339_0151 :
    rowColumnCheck integerGrams directData pair0339 151 = true :=
  row_decoded_column integerGrams directData pair0339 pair0151 151 pair_query0151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339 pair0151 5 19 2 20 0 0 0 0 0 pair_query0339.permutations pair_query0151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0339 pair0151 339 151 142 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0151 holo_map142 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    20 19 132 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 20 2 19 10 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 20 5 10 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1275 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 2 5 132 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0339_0276 :
    rowColumnCheck integerGrams directData pair0339 276 = true :=
  row_decoded_column integerGrams directData pair0339 pair0276 276 pair_query0276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339 pair0276 5 19 4 18 0 0 0 0 0 pair_query0339.permutations pair_query0276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0339 pair0276 339 276 142 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0276 holo_map142 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    18 19 8 1 11 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0464 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 18 4 19 134 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0353 ordered_query0287 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 4 18 5 134 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1277 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 4 5 8 1 34 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0339_0339 :
    rowColumnCheck integerGrams directData pair0339 339 = true :=
  row_decoded_column integerGrams directData pair0339 pair0339 339 pair_query0339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0339 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339
    pair0339 5 19 5 19 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0339.permutations pair_query0339.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0339 pair0339 339 339 142 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0339 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 19 19 0 0 5 19 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 5
    19 142 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0354 ordered_query0354 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 5 19 5 142 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1278
    ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 5 5 0 0 19 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1292 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1278 (by decide +kernel) )) scalar056_13)

theorem coefficient_0339_0397 :
    rowColumnCheck integerGrams directData pair0339 397 = true :=
  row_decoded_column integerGrams directData pair0339 pair0397 397 pair_query0397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0397 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339 pair0397 5 19 6 16 0 0 0 0 0 pair_query0339.permutations pair_query0397.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0339 pair0397 339 397 142 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0397 holo_map142 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6
    16 19 128 1 31 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 16 6 19 14 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query0421 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 6 16 5 14 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1279 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 6 5 128 1 14 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )) scalar065_10)

theorem coefficient_0339_0458 :
    rowColumnCheck integerGrams directData pair0339 458 = true :=
  row_decoded_column integerGrams directData pair0339 pair0458 458 pair_query0458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0458 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339
    pair0458 5 19 7 17 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0339.permutations pair_query0458.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0339 pair0458 339 458 142 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0458
    holo_map142 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 17 19 136 1 21 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0864 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 7 19 6 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0352 ordered_query0488 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 7 17 5 6 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1280
    ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 7 5 136 1 34 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1290 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1391
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0339_0637 :
    rowColumnCheck integerGrams directData pair0339 637 = true :=
  row_decoded_column integerGrams directData pair0339 pair0637 637 pair_query0637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0637 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0339 pair0637 5 19 10 22 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0339.permutations
    pair_query0637.permutations (row_hnum_of_cached_queries integerGrams directData pair0339 pair0637 339 637 142 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0339
    pair_query0637 holo_map142 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 22 19 192 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    22 10 19 78 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0357 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 22 5 78 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1283
    ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 10 5 192 2 2 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1295 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0339_0854 :
    rowColumnCheck integerGrams directData pair0339 854 = true :=
  row_decoded_column integerGrams directData pair0339 pair0854 854 pair_query0854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0854 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339
    pair0854 5 19 14 21 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0339.permutations pair_query0854.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0339 pair0854 339 854 142 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0854 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 21 19 196 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 14 19 74 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0356 ordered_query0957 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 14 21 5 74 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1287 ordered_query1412
    mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 14 5 196 2 2 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) )) scalar056_06)

theorem coefficient_0339_1384 :
    rowColumnCheck integerGrams directData pair0339 1384 = true :=
  row_decoded_column integerGrams directData pair0339 pair1384 1384 pair_query1384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair1384 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0339
    pair1384 5 19 25 34 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0339.permutations pair_query1384.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0339 pair1384 339 1384 142 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0339 pair_query1384 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 34 19 166 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0360 ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 25 19 40 2 2 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0369 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 25 34 5 40 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1298
    ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 34 25 5 166 3 14 9 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1307 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0339_1463 :
    rowColumnCheck integerGrams directData pair0339 1463 = true :=
  row_decoded_column integerGrams directData pair0339 pair1463 1463 pair_query1463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair1463 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0339 pair1463 5 19 27 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0339.permutations
    pair_query1463.permutations (row_hnum_of_cached_queries integerGrams directData pair0339 pair1463 339 1463 142 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0339
    pair_query1463 holo_map142 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 32 19 42 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0362 ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    32 27 19 164 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0367 ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27 32 5 164 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1300 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    32 27 5 42 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1305 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0655 (by decide +kernel) )) scalar056_02)

theorem coefficient_0340_0017 :
    rowColumnCheck integerGrams directData pair0340 17 = true :=
  row_decoded_column integerGrams directData pair0340 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0017 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0340 pair0017 5 20 0 17 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0340.permutations
    pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair0017 340 17 10 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 17 20 12 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 0 20 6 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0352 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 17 5 6 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1340
    ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 0 5 12 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1357 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0340_0082 :
    rowColumnCheck integerGrams directData pair0340 82 = true :=
  row_decoded_column integerGrams directData pair0340 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0082 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0340 pair0082 5 20 1 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0340.permutations
    pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair0082 340 82 10 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 16 20 4 1 11 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0336 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 1 20 14 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0351 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 1 16 5 14 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1341
    ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 1 5 4 1 14 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0561
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0340_0150 :
    rowColumnCheck integerGrams directData pair0340 150 = true :=
  row_decoded_column integerGrams directData pair0340 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0340 pair0150 5 20 2 19 0 0 0 0 0 pair_query0340.permutations pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0340 pair0150 340 150 10 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 19
    20 132 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 19 2 20 142 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0354 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 2 19 5 142 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 2 5 132 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0340_0213 :
    rowColumnCheck integerGrams directData pair0340 213 = true :=
  row_decoded_column integerGrams directData pair0340 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0340 pair0213 5 20 3 18 0 0 0 0 0 pair_query0340.permutations pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0340 pair0213 340 213 10 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 18
    20 140 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 18 3 20 134 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0353 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 3 18 5 134 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 3 5 140 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0340_0340 :
    rowColumnCheck integerGrams directData pair0340 340 = true :=
  row_decoded_column integerGrams directData pair0340 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0340 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0340
    pair0340 5 20 5 20 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0340.permutations pair_query0340.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0340 pair0340 340 340 10 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0340 holo_map010 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 20 20 0 0 5 20 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 5 20 10 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0355 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 20 5 10 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1345 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 5 5 0 0 20 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1360 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1345 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0340_0579 :
    rowColumnCheck integerGrams directData pair0340 579 = true :=
  row_decoded_column integerGrams directData pair0340 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0579 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0340 pair0579 5 20 9 21 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0340.permutations
    pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair0579 340 579 10 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 21 20 64 1 31 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0344 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 21 9 20 74 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0356 ordered_query0623 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 21 5 74 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1349 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 21 9 5 64 1 34 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1361 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1381 (by decide +kernel) )) scalar063_00)

theorem coefficient_0340_0802 :
    rowColumnCheck integerGrams directData pair0340 802 = true :=
  row_decoded_column integerGrams directData pair0340 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0802 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0340 pair0802 5 20 13 22 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0340.permutations
    pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair0802 340 802 10 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 22 20 68 1 21 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0348 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0874 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 22 13 20 78 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0357 ordered_query0891 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 22 5 78 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1353 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 22 13 5 68 1 24 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1362 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0991 (by decide +kernel) )) scalar063_00)

theorem coefficient_0340_1296 :
    rowColumnCheck integerGrams directData pair0340 1296 = true :=
  row_decoded_column integerGrams directData pair0340 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0340 pair1296 5 20 23 31 0 0 0 0 0 pair_query0340.permutations pair_query1296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0340 pair1296 340 1296 10 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1296 holo_map010 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 23
    31 20 46 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 31 23 20 36 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0366 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23 31 5 36 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query2082
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 31 23 5 46 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1371 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0340_1338 :
    rowColumnCheck integerGrams directData pair0340 1338 = true :=
  row_decoded_column integerGrams directData pair0340 pair1338 1338 pair_query1338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1338 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0340 pair1338 5 20 24 30 0 0 0 0 0 pair_query0340.permutations pair_query1338.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0340 pair1338 340 1338 10 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1338 holo_map010 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24
    30 20 38 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 24 20 44 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24 30 5 44 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1364 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30 24 5 38 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query1613 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0340_1383 :
    rowColumnCheck integerGrams directData pair0340 1383 = true :=
  row_decoded_column integerGrams directData pair0340 pair1383 1383 pair_query1383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1383 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0340 pair1383 5 20 25 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0340.permutations
    pair_query1383.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair1383 340 1383 10 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query1383 holo_map010 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 33 20 166 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0360 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 33 25 20 172 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0368 ordered_query1695 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 33 5 172 3 17 10 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1365 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 33 25 5 166 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1373 ordered_query1680 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0340_1423 :
    rowColumnCheck integerGrams directData pair0340 1423 = true :=
  row_decoded_column integerGrams directData pair0340 pair1423 1423 pair_query1423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1423 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0340
    pair1423 5 20 26 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0340.permutations pair_query1423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0340 pair1423 340 1423 10 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1423 holo_map010 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 32 20 174 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0361 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 26 20 164 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0367 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 32 5 164 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1366 ordered_query2149
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32 26 5 174 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1372 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0340_1849 :
    rowColumnCheck integerGrams directData pair0340 1849 = true :=
  row_decoded_column integerGrams directData pair0340 pair1849 1849 pair_query1849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1849 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0340 pair1849 5 20 38 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0340.permutations
    pair_query1849.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair1849 340 1849 10 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query1849 holo_map010 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 44 20 5 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0373 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    44 38 20 15 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0379 ordered_query2566 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 38 44 5 15 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1378
    ordered_query2953 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 38 5 5 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1384 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0340_2094 :
    rowColumnCheck integerGrams directData pair0340 2094 = true :=
  row_decoded_column integerGrams directData pair0340 pair2094 2094 pair_query2094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair2094 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0340 pair2094 5 20 48 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0340.permutations
    pair_query2094.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair2094 340 2094 10 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query2094 holo_map010 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 54 20 21 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0383 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    54 48 20 31 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0389 ordered_query3236 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 48 54 5 31 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1388
    ordered_query3623 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 48 5 21 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1394 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0340_2239 :
    rowColumnCheck integerGrams directData pair0340 2239 = true :=
  row_decoded_column integerGrams directData pair0340 pair2239 2239 pair_query2239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair2239 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0340 pair2239 5 20 58 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0340.permutations
    pair_query2239.permutations (row_hnum_of_cached_queries integerGrams directData pair0340 pair2239 340 2239 10 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0340
    pair_query2239 holo_map010 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 64 20 20 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0393 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 64 58 20 30 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0399 ordered_query3906 mixed_map030 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 58 64 5 30 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1398 ordered_query4293 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    64 58 5 20 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1404 ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0341_0088 :
    rowColumnCheck integerGrams directData pair0341 88 = true :=
  row_decoded_column integerGrams directData pair0341 pair0088 88 pair_query0088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0088 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341 pair0088 5 21 1 22 0 0 0 0 0 pair_query0341.permutations pair_query0088.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0341 pair0088 341 88 74 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0088 holo_map074 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 22
    21 4 1 11 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 22 1 21 78 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0357 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 1 22 5 78 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 1 5 4 1 24 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) )) scalar065_10)

theorem coefficient_0341_0341 :
    rowColumnCheck integerGrams directData pair0341 341 = true :=
  row_decoded_column integerGrams directData pair0341 pair0341 341 pair_query0341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0341 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341
    pair0341 5 21 5 21 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0341.permutations pair_query0341.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0341 pair0341 341 341 74 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0341 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 21 21 0 0 5 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 5
    21 74 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0356 ordered_query0356 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 5 21 5 74 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1412
    ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 5 5 0 0 21 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1428 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1412 (by decide +kernel) )) scalar056_13)

theorem coefficient_0341_0578 :
    rowColumnCheck integerGrams directData pair0341 578 = true :=
  row_decoded_column integerGrams directData pair0341 pair0578 578 pair_query0578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0578 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341
    pair0578 5 21 9 20 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0341.permutations pair_query0578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0341 pair0578 341 578 74 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0578
    holo_map074 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 20 21 64 1 31 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0344 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    20 9 21 10 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0355 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 20 5 10 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1416
    ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 9 5 64 1 24 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1427 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0981
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0341_0743 :
    rowColumnCheck integerGrams directData pair0341 743 = true :=
  row_decoded_column integerGrams directData pair0341 pair0743 743 pair_query0743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0743 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341 pair0743 5 21 12 17 0 0 0 0 0 pair_query0341.permutations pair_query0743.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0341 pair0743 341 743 74 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0743 holo_map074 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12
    17 21 76 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 17 12 21 6 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 12 17 5 6 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 12 5 76 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0341_0796 :
    rowColumnCheck integerGrams directData pair0341 796 = true :=
  row_decoded_column integerGrams directData pair0341 pair0796 796 pair_query0796.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0796 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341 pair0796 5 21 13 16 0 0 0 0 0 pair_query0341.permutations pair_query0796.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0341 pair0796 341 796 74 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0796 holo_map074 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13
    16 21 68 1 21 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0844 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 16 13 21 14 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 16 5 14 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1420 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 13 5 68 1 14 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_0341_0852 :
    rowColumnCheck integerGrams directData pair0341 852 = true :=
  row_decoded_column integerGrams directData pair0341 pair0852 852 pair_query0852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0852 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341
    pair0852 5 21 14 19 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0341.permutations pair_query0852.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0341 pair0852 341 852 74 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0852 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 19 21 196 2 23 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 14 21 142 3 3 6 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0354 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 19 5 142 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1421 ordered_query1278
    mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 14 5 196 2 11 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) )) scalar056_06)

theorem coefficient_0341_0903 :
    rowColumnCheck integerGrams directData pair0341 903 = true :=
  row_decoded_column integerGrams directData pair0341 pair0903 903 pair_query0903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0903 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0341 pair0903 5 21 15 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0341.permutations
    pair_query0903.permutations (row_hnum_of_cached_queries integerGrams directData pair0341 pair0903 341 903 74 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0341
    pair_query0903 holo_map074 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 18 21 204 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    18 15 21 134 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0353 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 18 5 134 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1422
    ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 15 5 204 2 11 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1425 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0341_1344 :
    rowColumnCheck integerGrams directData pair0341 1344 = true :=
  row_decoded_column integerGrams directData pair0341 pair1344 1344 pair_query1344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair1344 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0341
    pair1344 5 21 24 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0341.permutations pair_query1344.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0341 pair1344 341 1344 74 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0341 pair_query1344 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 36 21 38 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0359 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 36 24 21 108 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0371 ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24 36 5 108 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1431 ordered_query2417
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 24 5 38 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1443 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0341_1539 :
    rowColumnCheck integerGrams directData pair0341 1539 = true :=
  row_decoded_column integerGrams directData pair0341 pair1539 1539 pair_query1539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair1539 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0341 pair1539 5 21 29 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0341.permutations
    pair_query1539.permutations (row_hnum_of_cached_queries integerGrams directData pair0341 pair1539 341 1539 74 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0341
    pair_query1539 holo_map074 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 31 21 110 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0364 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 31 29 21 36 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0366 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 31 5 36 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1436 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 31 29 5 110 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1438 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0342_0087 :
    rowColumnCheck integerGrams directData pair0342 87 = true :=
  row_decoded_column integerGrams directData pair0342 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0342 pair0087 5 22 1 21 0 0 0 0 0 pair_query0342.permutations pair_query0087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0342 pair0087 342 87 78 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0087 holo_map078 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 21
    22 4 1 11 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0464 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 21 1 22 74 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0356 ordered_query0089 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 1 21 5 74 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1475 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 1 5 4 1 34 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1361 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
