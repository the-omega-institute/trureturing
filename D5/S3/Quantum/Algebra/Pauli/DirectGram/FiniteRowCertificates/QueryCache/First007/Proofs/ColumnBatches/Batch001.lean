/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch001.coefficient_0450_1057
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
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

theorem coefficient_0450_1057 :
    rowColumnCheck integerGrams directData pair0450 1057 = true :=
  row_decoded_column integerGrams directData pair0450 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1057 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0450 pair1057 7 9 18 22 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0450.permutations
    pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData pair0450 pair1057 450 1057 200 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0450
    pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 22 9 14 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0487 ordered_query1483 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    22 18 9 198 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0491 ordered_query1215 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 18 22 7 198 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0621 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    22 18 7 14 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0625 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_0450_1379 :
    rowColumnCheck integerGrams directData pair0450 1379 = true :=
  row_decoded_column integerGrams directData pair0450 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1379 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0450 pair1379 7 9 25 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0450.permutations
    pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData pair0450 pair1379 450 1379 200 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0450
    pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 29 9 46 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0494 ordered_query1952 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    29 25 9 230 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0498 ordered_query1684 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 25 29 7 230 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0628 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    29 25 7 46 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0632 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_0450_1652 :
    rowColumnCheck integerGrams directData pair0450 1652 = true :=
  row_decoded_column integerGrams directData pair0450 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1652 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0450 pair1652 7 9 32 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0450.permutations
    pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData pair0450 pair1652 450 1652 200 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0450
    pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 36 9 44 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0501 ordered_query2421 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    36 32 9 228 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0505 ordered_query2153 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 32 36 7 228 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0635 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    36 32 7 44 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0639 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_0450_1876 :
    rowColumnCheck integerGrams directData pair0450 1876 = true :=
  row_decoded_column integerGrams directData pair0450 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair1876 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0450 pair1876 7 9 39 43 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0450.permutations
    pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData pair0450 pair1876 450 1876 200 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0450
    pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 43 9 13 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0508 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    43 39 9 197 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0512 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 43 7 197 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0642 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    43 39 7 13 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0646 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_0450_2111 :
    rowColumnCheck integerGrams directData pair0450 2111 = true :=
  row_decoded_column integerGrams directData pair0450 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair2111 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0450 pair2111 7 9 49 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0450.permutations
    pair_query2111.permutations (row_hnum_of_cached_queries integerGrams directData pair0450 pair2111 450 2111 200 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0450
    pair_query2111 holo_map200 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 53 9 29 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0518 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    53 49 9 213 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0522 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 53 7 213 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0652 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    53 49 7 29 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0656 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_0450_2246 :
    rowColumnCheck integerGrams directData pair0450 2246 = true :=
  row_decoded_column integerGrams directData pair0450 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0450 pair2246 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0450 pair2246 7 9 59 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0450.permutations
    pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData pair0450 pair2246 450 2246 200 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0450
    pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 63 9 28 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0528 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    63 59 9 212 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0532 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 63 7 212 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0662 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    63 59 7 28 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0666 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_0451_0013 :
    rowColumnCheck integerGrams directData pair0451 13 = true :=
  row_decoded_column integerGrams directData pair0451 pair0013 13 pair_query0013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0013 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0451 pair0013 7 10 0 13 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0451.permutations
    pair_query0013.permutations (row_hnum_of_cached_queries integerGrams directData pair0451 pair0013 451 13 72 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0451
    pair_query0013 holo_map072 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 13 10 132 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    13 0 10 204 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0482 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 13 7 204 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0670
    ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 0 7 132 2 22 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0683 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0451_0078 :
    rowColumnCheck integerGrams directData pair0451 78 = true :=
  row_decoded_column integerGrams directData pair0451 pair0078 78 pair_query0078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0078 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692) +
    (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair0078 7 10 1 12 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0451.permutations pair_query0078.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair0078 451 78 72 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0078 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 12 10 140 2 19 24 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0470 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 1 10 196 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 12 7 196 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0671 ordered_query0811
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 1 7 140 2 21 8 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) )) scalar056_00)

theorem coefficient_0451_0146 :
    rowColumnCheck integerGrams directData pair0451 146 = true :=
  row_decoded_column integerGrams directData pair0451 pair0146 146 pair_query0146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451 pair0146 7 10 2 15 0 0 0 0 0 pair_query0451.permutations pair_query0146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0451 pair0146 451 146 72 2 12 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0146 holo_map072 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    15 10 12 2 19 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 15 2 10 68 1 23 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0922 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 15 7 68 1 12 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 2 7 12 2 22 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_0451_0209 :
    rowColumnCheck integerGrams directData pair0451 209 = true :=
  row_decoded_column integerGrams directData pair0451 pair0209 209 pair_query0209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451 pair0209 7 10 3 14 0 0 0 0 0 pair_query0451.permutations pair_query0209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0451 pair0209 451 209 72 2 12 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0209 holo_map072 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    14 10 4 1 13 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 14 3 10 76 2 23 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 14 7 76 2 18 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 3 7 4 1 22 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0883 (by decide +kernel) )) scalar065_10)

theorem coefficient_0451_0267 :
    rowColumnCheck integerGrams directData pair0451 267 = true :=
  row_decoded_column integerGrams directData pair0451 pair0267 267 pair_query0267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451 pair0267 7 10 4 9 0 0 0 0 0 pair_query0451.permutations pair_query0267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0451 pair0267 451 267 72 2 12 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0267 holo_map072 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    7 4 9 10 128 1 11 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 9 4 10 200 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0478 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 9 7 200 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 4 7 128 1 22 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0881 (by decide +kernel) )) scalar065_10)

theorem coefficient_0451_0328 :
    rowColumnCheck integerGrams directData pair0451 328 = true :=
  row_decoded_column integerGrams directData pair0451 pair0328 328 pair_query0328.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0328 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451 pair0328 7 10 5 8 0 0 0 0 0 pair_query0451.permutations pair_query0328.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0451 pair0328 451 328 72 2 12 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0328 holo_map072 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    7 5 8 10 136 1 31 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1242 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 8 5 10 192 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 8 7 192 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 5 7 136 1 12 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) )) scalar065_10)

theorem coefficient_0451_0392 :
    rowColumnCheck integerGrams directData pair0451 392 = true :=
  row_decoded_column integerGrams directData pair0451 pair0392 392 pair_query0392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0392 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0451 pair0392 7 10 6 11 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0451.permutations
    pair_query0392.permutations (row_hnum_of_cached_queries integerGrams directData pair0451 pair0392 451 392 72 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query0451 pair_query0392 holo_map072 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 11 10 8 1 31 32 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0475 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1272 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 11 6 10 64 1 33 32 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0480 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 11 7 64 1 22 23 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0676 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0903 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 11 6 7 8 1 22 21 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0681 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0901 (by decide +kernel) )) scalar056_11)

theorem coefficient_0451_0451 :
    rowColumnCheck integerGrams directData pair0451 451 = true :=
  row_decoded_column integerGrams directData pair0451 pair0451 451 pair_query0451.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair0451 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair0451 7 10 7 10 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0451.permutations pair_query0451.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair0451 451 451 72 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query0451 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 10 10 0 0 7 10 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 7
    10 72 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0479 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 10 7 72 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0677
    ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 7 7 0 0 10 7 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0680 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0677 (by decide +kernel) )) scalar056_15)

theorem coefficient_0451_1008 :
    rowColumnCheck integerGrams directData pair0451 1008 = true :=
  row_decoded_column integerGrams directData pair0451 pair1008 1008 pair_query1008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair1008 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair1008 7 10 17 22 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0451.permutations pair_query1008.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair1008 451 1008 72 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query1008 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 22 10 142 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0486 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 17 10 198 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0491 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 22 7 198 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0687 ordered_query1481
    mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 17 7 142 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0692 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0451_1337 :
    rowColumnCheck integerGrams directData pair0451 1337 = true :=
  row_decoded_column integerGrams directData pair0451 pair1337 1337 pair_query1337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair1337 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair1337 7 10 24 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0451.permutations pair_query1337.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair1337 451 1337 72 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query1337 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 29 10 174 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0493 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 24 10 230 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0498 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 29 7 230 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0694 ordered_query1950
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 24 7 174 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0699 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0451_1617 :
    rowColumnCheck integerGrams directData pair0451 1617 = true :=
  row_decoded_column integerGrams directData pair0451 pair1617 1617 pair_query1617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair1617 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair1617 7 10 31 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0451.permutations pair_query1617.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair1617 451 1617 72 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query1617 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 36 10 172 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0500 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 36 31 10 228 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0505 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 36 7 228 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0701 ordered_query2419
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 31 7 172 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0706 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0451_1848 :
    rowColumnCheck integerGrams directData pair0451 1848 = true :=
  row_decoded_column integerGrams directData pair0451 pair1848 1848 pair_query1848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair1848 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair1848 7 10 38 43 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0451.permutations pair_query1848.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair1848 451 1848 72 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query1848 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 43 10 141 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0507 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 38 10 197 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0512 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 43 7 197 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0708 ordered_query2888
    mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 38 7 141 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0713 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0451_2093 :
    rowColumnCheck integerGrams directData pair0451 2093 = true :=
  row_decoded_column integerGrams directData pair0451 pair2093 2093 pair_query2093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair2093 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair2093 7 10 48 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0451.permutations pair_query2093.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair2093 451 2093 72 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query2093 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 48 53 10 157 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0517 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 53 48 10 213 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0522 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 53 7 213 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0718 ordered_query3558
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 48 7 157 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0723 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0451_2238 :
    rowColumnCheck integerGrams directData pair0451 2238 = true :=
  row_decoded_column integerGrams directData pair0451 pair2238 2238 pair_query2238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0451 pair2238 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0451
    pair2238 7 10 58 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0451.permutations pair_query2238.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0451 pair2238 451 2238 72 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0451 pair_query2238 holo_map072
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 58 63 10 156 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0527 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 63 58 10 212 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0532 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 63 7 212 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0728 ordered_query4228
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 58 7 156 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0733 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_0452_0012 :
    rowColumnCheck integerGrams directData pair0452 12 = true :=
  row_decoded_column integerGrams directData pair0452 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair0012 7 11 0 12 0 0 0 0 0 pair_query0452.permutations pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair0012 452 12 64 1 13 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0
    12 11 132 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0469 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 12 0 11 196 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 12 7 196 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0737 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 0 7 132 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0007 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_0079 :
    rowColumnCheck integerGrams directData pair0452 79 = true :=
  row_decoded_column integerGrams directData pair0452 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair0079 7 11 1 13 0 0 0 0 0 pair_query0452.permutations pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair0079 452 79 64 1 13 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    13 11 140 2 19 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 13 1 11 204 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 13 7 204 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 1 7 140 2 23 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0074
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_0145 :
    rowColumnCheck integerGrams directData pair0452 145 = true :=
  row_decoded_column integerGrams directData pair0452 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair0145 7 11 2 14 0 0 0 0 0 pair_query0452.permutations pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair0145 452 145 64 1 13 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    14 11 12 2 19 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 14 2 11 76 2 23 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 14 7 76 2 19 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 2 7 12 2 23 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_0210 :
    rowColumnCheck integerGrams directData pair0452 210 = true :=
  row_decoded_column integerGrams directData pair0452 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair0210 7 11 3 15 0 0 0 0 0 pair_query0452.permutations pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair0210 452 210 64 1 13 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    15 11 4 1 13 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0553 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 15 3 11 68 1 23 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0923
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 15 7 68 1 13 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 3 7 4 1 23 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0923 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_0266 :
    rowColumnCheck integerGrams directData pair0452 266 = true :=
  row_decoded_column integerGrams directData pair0452 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0266 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair0266 7 11 4 8 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0452.permutations
    pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair0266 452 266 64 1 13 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 8 11 128 1 11 2 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0473 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0442 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 8 4 11 192 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0477 ordered_query0279 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 8 7 192 2 21 20 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0741 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 8 4 7 128 1 12 1 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0745 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0481 (by decide +kernel) )) scalar065_11)

theorem coefficient_0452_0329 :
    rowColumnCheck integerGrams directData pair0452 329 = true :=
  row_decoded_column integerGrams directData pair0452 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0329 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair0329 7 11 5 9 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0452.permutations
    pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair0329 452 329 64 1 13 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0452
    pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 9 11 136 1 31 22 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0474 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    9 5 11 200 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0478 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 9 7 200 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0742
    ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 5 7 136 1 32 21 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0746 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1301
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0452_0391 :
    rowColumnCheck integerGrams directData pair0452 391 = true :=
  row_decoded_column integerGrams directData pair0452 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0391 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair0391 7 11 6 10 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0452.permutations
    pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair0391 452 391 64 1 13 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0452
    pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 10 11 8 1 31 22 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0475 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    10 6 11 72 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0479 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 10 7 72 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 6 7 8 1 32 21 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0747 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1301 (by decide +kernel) )) scalar065_13)

theorem coefficient_0452_0452 :
    rowColumnCheck integerGrams directData pair0452 452 = true :=
  row_decoded_column integerGrams directData pair0452 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0452 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452
    pair0452 7 11 7 11 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0452.permutations pair_query0452.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0452 pair0452 452 452 64 1 13 13 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query0452 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 11 11 0 0 7 11 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 7
    11 64 1 33 33 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0480 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1353 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 11 7 64 1 23 23 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0744
    ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0943 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 7 7 0 0 11 7 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0748 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0744 (by decide +kernel) )) scalar065_14)

theorem coefficient_0452_0958 :
    rowColumnCheck integerGrams directData pair0452 958 = true :=
  row_decoded_column integerGrams directData pair0452 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair0958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair0958 7 11 16 22 0 0 0 0 0 pair_query0452.permutations pair_query0958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair0958 452 958 64 1 13 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query0958 holo_map064 holo_dim1 holo_nums1 entry_holo1_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    16 22 11 134 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 22 16 11 198 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0491 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 16 22 7 198 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 16 7 134 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0759 ordered_query1079 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_1151 :
    rowColumnCheck integerGrams directData pair0452 1151 = true :=
  row_decoded_column integerGrams directData pair0452 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1151 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair1151 7 11 20 21 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0452.permutations
    pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair1151 452 1151 64 1 13 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 21 11 130 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0489 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 21 20 11 194 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0490 ordered_query1351 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 20 21 7 194 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0757 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 21 20 7 130 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0758 ordered_query1347 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0452_1294 :
    rowColumnCheck integerGrams directData pair0452 1294 = true :=
  row_decoded_column integerGrams directData pair0452 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair1294 7 11 23 29 0 0 0 0 0 pair_query0452.permutations pair_query1294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair1294 452 1294 64 1 13 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query1294 holo_map064 holo_dim1 holo_nums1 entry_holo1_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    23 29 11 166 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 29 23 11 230 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0498 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 23 29 7 230 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 23 7 166 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0766 ordered_query1548 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_1459 :
    rowColumnCheck integerGrams directData pair0452 1459 = true :=
  row_decoded_column integerGrams directData pair0452 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1459 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair1459 7 11 27 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0452.permutations
    pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair1459 452 1459 64 1 13 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 28 11 162 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0496 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 28 27 11 226 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0497 ordered_query1820 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 27 28 7 226 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0764 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 28 27 7 162 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0765 ordered_query1816 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0452_1581 :
    rowColumnCheck integerGrams directData pair0452 1581 = true :=
  row_decoded_column integerGrams directData pair0452 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair1581 7 11 30 36 0 0 0 0 0 pair_query0452.permutations pair_query1581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair1581 452 1581 64 1 13 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query1581 holo_map064 holo_dim1 holo_nums1 entry_holo1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    30 36 11 164 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 36 30 11 228 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0505 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 30 36 7 228 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 36 30 7 164 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0773 ordered_query2017 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_1718 :
    rowColumnCheck integerGrams directData pair0452 1718 = true :=
  row_decoded_column integerGrams directData pair0452 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1718 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair1718 7 11 34 35 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0452.permutations
    pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair1718 452 1718 64 1 13 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 35 11 160 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0503 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 35 34 11 224 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0504 ordered_query2289 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 34 35 7 224 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0771 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 34 7 160 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0772 ordered_query2285
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0452_1819 :
    rowColumnCheck integerGrams directData pair0452 1819 = true :=
  row_decoded_column integerGrams directData pair0452 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair1819 7 11 37 43 0 0 0 0 0 pair_query0452.permutations pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair1819 452 1819 64 1 13 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    37 43 11 133 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 43 37 11 197 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0512 ordered_query2490 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 37 43 7 197 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0774 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 43 37 7 133 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0780 ordered_query2486 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_1928 :
    rowColumnCheck integerGrams directData pair0452 1928 = true :=
  row_decoded_column integerGrams directData pair0452 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair1928 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair1928 7 11 41 42 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0452.permutations
    pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair1928 452 1928 64 1 13 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 42 11 129 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0510 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 42 41 11 193 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0511 ordered_query2758 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 41 42 7 193 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0778 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 42 41 7 129 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0779 ordered_query2754 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0452_2074 :
    rowColumnCheck integerGrams directData pair0452 2074 = true :=
  row_decoded_column integerGrams directData pair0452 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair2074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair2074 7 11 47 53 0 0 0 0 0 pair_query0452.permutations pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair2074 452 2074 64 1 13 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    47 53 11 149 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 53 47 11 213 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0522 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 47 53 7 213 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 53 47 7 149 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0790 ordered_query3156 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_2143 :
    rowColumnCheck integerGrams directData pair0452 2143 = true :=
  row_decoded_column integerGrams directData pair0452 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair2143 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair2143 7 11 51 52 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0452.permutations
    pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair2143 452 2143 64 1 13 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 52 11 145 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0520 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 52 51 11 209 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0521 ordered_query3428 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 51 52 7 209 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0788 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 52 51 7 145 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0789 ordered_query3424 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0452_2229 :
    rowColumnCheck integerGrams directData pair0452 2229 = true :=
  row_decoded_column integerGrams directData pair0452 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair2229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0452 pair2229 7 11 57 63 0 0 0 0 0 pair_query0452.permutations pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0452 pair2229 452 2229 64 1 13 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0452 pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    57 63 11 148 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 63 57 11 212 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0532 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 57 63 7 212 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0794 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 63 57 7 148 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0800 ordered_query3826 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_0452_2258 :
    rowColumnCheck integerGrams directData pair0452 2258 = true :=
  row_decoded_column integerGrams directData pair0452 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0452 pair2258 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0452 pair2258 7 11 61 62 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0452.permutations
    pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData pair0452 pair2258 452 2258 64 1 13 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query0452 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 62 11 144 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0530 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 62 61 11 208 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0531 ordered_query4098 mixed_map208
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 61 62 7 208 3 5 12 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0798 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 62 61 7 144 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0799 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_0453_0011 :
    rowColumnCheck integerGrams directData pair0453 11 = true :=
  row_decoded_column integerGrams directData pair0453 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0011 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair0011 7 12 0 11 0 0 0 0 0 pair_query0453.permutations pair_query0011.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair0011 453 11 196 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query0011 holo_map196 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0
    11 12 132 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0469 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 11 0 12 64 1 33 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 11 7 64 1 10 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 0 7 132 2 24 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0007 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_0076 :
    rowColumnCheck integerGrams directData pair0453 76 = true :=
  row_decoded_column integerGrams directData pair0453 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0076 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453
    pair0076 7 12 1 10 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query0453.permutations pair_query0076.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0453 pair0076 453 76 196 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0453 pair_query0076
    holo_map196 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 10 12 140 2 19 21 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query0470 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    10 1 12 72 2 27 1 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0479 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 10 7 72 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0805
    ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 1 7 140 2 24 8 28 1 (-1)
    (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0814 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680
    (by decide +kernel) )) scalar056_08)

theorem coefficient_0453_0140 :
    rowColumnCheck integerGrams directData pair0453 140 = true :=
  row_decoded_column integerGrams directData pair0453 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0140 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0453 pair0140 7 12 2 9 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0453.permutations
    pair_query0140.permutations (row_hnum_of_cached_queries integerGrams directData pair0453 pair0140 453 140 196 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0453
    pair_query0140 holo_map196 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2 9 12 12 2 19 21 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0471 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    9 2 12 200 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0478 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 9 7 200 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0806
    ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 2 7 12 2 24 8 28 1 1
    (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0813 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680
    (by decide +kernel) )) scalar056_03)

theorem coefficient_0453_0203 :
    rowColumnCheck integerGrams directData pair0453 203 = true :=
  row_decoded_column integerGrams directData pair0453 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0203 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair0203 7 12 3 8 0 0 0 0 0 pair_query0453.permutations pair_query0203.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair0203 453 203 196 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query0203 holo_map196 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    3 8 12 4 1 13 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 8 3 12 192 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 8 7 192 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 3 7 4 1 30 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1203 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_0273 :
    rowColumnCheck integerGrams directData pair0453 273 = true :=
  row_decoded_column integerGrams directData pair0453 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0273 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0453 pair0273 7 12 4 15 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0453.permutations
    pair_query0273.permutations (row_hnum_of_cached_queries integerGrams directData pair0453 pair0273 453 273 196 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0453 pair_query0273 holo_map196 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 15 12 128 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0473 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 15 4 12 68 1 23 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0484 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 15 7 68 1 30 33 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0808 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 15 4 7 128 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) )) scalar056_09)

theorem coefficient_0453_0334 :
    rowColumnCheck integerGrams directData pair0453 334 = true :=
  row_decoded_column integerGrams directData pair0453 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair0334 7 12 5 14 0 0 0 0 0 pair_query0453.permutations pair_query0334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair0334 453 334 196 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query0334 holo_map196 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    5 14 12 136 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 14 5 12 76 2 23 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 14 7 76 2 24 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0945 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 5 7 136 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query0818 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_0394 :
    rowColumnCheck integerGrams directData pair0453 394 = true :=
  row_decoded_column integerGrams directData pair0453 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0394 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair0394 7 12 6 13 0 0 0 0 0 pair_query0453.permutations pair_query0394.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair0394 453 394 196 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query0394 holo_map196 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    6 13 12 8 1 31 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 13 6 12 204 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 13 7 204 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 6 7 8 1 3 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_0453 :
    rowColumnCheck integerGrams directData pair0453 453 = true :=
  row_decoded_column integerGrams directData pair0453 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair0453 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0453 pair0453 7 12 7 12 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0453.permutations
    pair_query0453.permutations (row_hnum_of_cached_queries integerGrams directData pair0453 pair0453 453 453 196 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0453
    pair_query0453 holo_map196 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 12 12 0 0 7 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0476 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 12 7 12 196 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 12 7 196 2 24 24 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0811 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    12 7 7 0 0 12 7 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0816 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0811 (by decide +kernel) )) scalar056_14)

theorem coefficient_0453_1104 :
    rowColumnCheck integerGrams directData pair0453 1104 = true :=
  row_decoded_column integerGrams directData pair0453 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair1104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair1104 7 12 19 21 0 0 0 0 0 pair_query0453.permutations pair_query1104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair1104 453 1104 196 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query1104 holo_map196 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    19 21 12 6 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query1419 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 21 19 12 194 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0490 ordered_query1285 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 19 21 7 194 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0823 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 21 19 7 6 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query1280 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_1419 :
    rowColumnCheck integerGrams directData pair0453 1419 = true :=
  row_decoded_column integerGrams directData pair0453 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair1419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair1419 7 12 26 28 0 0 0 0 0 pair_query0453.permutations pair_query1419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair1419 453 1419 196 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query1419 holo_map196 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    26 28 12 38 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0495 ordered_query1888 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 28 26 12 226 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0497 ordered_query1754 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 26 28 7 226 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0830 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 28 26 7 38 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query1749 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_1685 :
    rowColumnCheck integerGrams directData pair0453 1685 = true :=
  row_decoded_column integerGrams directData pair0453 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair1685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair1685 7 12 33 35 0 0 0 0 0 pair_query0453.permutations pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair1685 453 1685 196 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    33 35 12 36 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0502 ordered_query2357 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 35 33 12 224 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0504 ordered_query2223 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 33 35 7 224 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0837 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 35 33 7 36 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_1902 :
    rowColumnCheck integerGrams directData pair0453 1902 = true :=
  row_decoded_column integerGrams directData pair0453 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair1902 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair1902 7 12 40 42 0 0 0 0 0 pair_query0453.permutations pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair1902 453 1902 196 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    40 42 12 5 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0509 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 42 40 12 193 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0511 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 40 42 7 193 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 40 7 5 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query2687 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_2127 :
    rowColumnCheck integerGrams directData pair0453 2127 = true :=
  row_decoded_column integerGrams directData pair0453 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair2127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair2127 7 12 50 52 0 0 0 0 0 pair_query0453.permutations pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair2127 453 2127 196 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    50 52 12 21 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0519 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 52 50 12 209 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0521 ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 50 52 7 209 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52 50 7 21 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query3357 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_0453_2252 :
    rowColumnCheck integerGrams directData pair0453 2252 = true :=
  row_decoded_column integerGrams directData pair0453 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0453 pair2252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0453 pair2252 7 12 60 62 0 0 0 0 0 pair_query0453.permutations pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0453 pair2252 453 2252 196 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0453 pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    60 62 12 20 2 4 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0529 ordered_query4166 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 62 60 12 208 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0531 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 60 62 7 208 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 62 60 7 20 2 9 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) )) scalar065_10)

theorem coefficient_0454_0010 :
    rowColumnCheck integerGrams directData pair0454 10 = true :=
  row_decoded_column integerGrams directData pair0454 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0010 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0454 pair0010 7 13 0 10 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0454.permutations
    pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData pair0454 pair0010 454 10 204 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0454
    pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 10 13 132 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    10 0 13 72 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0479 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 10 7 72 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0871
    ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 0 7 132 2 27 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0881 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0454_0077 :
    rowColumnCheck integerGrams directData pair0454 77 = true :=
  row_decoded_column integerGrams directData pair0454 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454 pair0077 7 13 1 11 0 0 0 0 0 pair_query0454.permutations pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0454 pair0077 454 77 204 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    11 13 140 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 11 1 13 64 1 33 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 11 7 64 1 11 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 1 7 140 2 26 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0074
    mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_0454_0139 :
    rowColumnCheck integerGrams directData pair0454 139 = true :=
  row_decoded_column integerGrams directData pair0454 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0139 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair0139 7 13 2 8 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0454.permutations pair_query0139.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair0139 454 139 204 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0454 pair_query0139 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2 8 13 12 2 19 20 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0471 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 2 13 192 2 25 8 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0477 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 8 7 192 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0543
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 2 7 12 2 25 8 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0879 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_00)

theorem coefficient_0454_0204 :
    rowColumnCheck integerGrams directData pair0454 204 = true :=
  row_decoded_column integerGrams directData pair0454 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454 pair0204 7 13 3 9 0 0 0 0 0 pair_query0454.permutations pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0454 pair0204 454 204 204 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    3 9 13 4 1 13 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0541 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 9 3 13 200 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0478 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 9 7 200 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 3 7 4 1 31 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1243 (by decide +kernel) )) scalar065_10)

theorem coefficient_0454_0272 :
    rowColumnCheck integerGrams directData pair0454 272 = true :=
  row_decoded_column integerGrams directData pair0454 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0272 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454 pair0272 7 13 4 14 0 0 0 0 0 pair_query0454.permutations pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0454 pair0272 454 272 204 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    4 14 13 128 1 11 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 14 4 13 76 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0483 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 14 7 76 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query0945 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 4 7 128 1 33 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query0885 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) )) scalar065_10)

theorem coefficient_0454_0335 :
    rowColumnCheck integerGrams directData pair0454 335 = true :=
  row_decoded_column integerGrams directData pair0454 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0335 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0454 pair0335 7 13 5 15 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0454.permutations
    pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData pair0454 pair0335 454 335 204 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0454
    pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 15 13 136 1 31 33 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0474 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1273 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 15 5 13 68 1 23 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0484 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0941 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 15 7 68 1 31 33 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0876 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1273 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 15 5 7 136 1 23 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0886 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0941 (by decide +kernel) )) scalar056_11)

theorem coefficient_0454_0393 :
    rowColumnCheck integerGrams directData pair0454 393 = true :=
  row_decoded_column integerGrams directData pair0454 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0393 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454 pair0393 7 13 6 12 0 0 0 0 0 pair_query0454.permutations pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0454 pair0393 454 393 204 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    6 12 13 8 1 31 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1243 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 12 6 13 196 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 12 7 196 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 6 7 8 1 13 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0541 (by decide +kernel) )) scalar065_10)

theorem coefficient_0454_0454 :
    rowColumnCheck integerGrams directData pair0454 454 = true :=
  row_decoded_column integerGrams directData pair0454 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair0454 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair0454 7 13 7 13 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0454.permutations pair_query0454.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair0454 454 454 204 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query0454 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 13 13 0 0 7 13 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 7
    13 204 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0482 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 13 7 204 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0878
    ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 7 7 0 0 13 7 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0884 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0878 (by decide +kernel) )) scalar056_15)

theorem coefficient_0454_1056 :
    rowColumnCheck integerGrams directData pair0454 1056 = true :=
  row_decoded_column integerGrams directData pair0454 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair1056 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair1056 7 13 18 21 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0454.permutations pair_query1056.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair1056 454 1056 204 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query1056 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 21 13 14 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0487 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 18 13 194 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0490 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 21 7 194 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0889 ordered_query1414
    mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 18 7 14 3 6 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0892 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0454_1378 :
    rowColumnCheck integerGrams directData pair0454 1378 = true :=
  row_decoded_column integerGrams directData pair0454 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair1378 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair1378 7 13 25 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0454.permutations pair_query1378.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair1378 454 1378 204 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query1378 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 28 13 46 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0494 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 28 25 13 226 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0497 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 28 7 226 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0896 ordered_query1883
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 25 7 46 3 6 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0899 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0454_1651 :
    rowColumnCheck integerGrams directData pair0454 1651 = true :=
  row_decoded_column integerGrams directData pair0454 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair1651 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair1651 7 13 32 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0454.permutations pair_query1651.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair1651 454 1651 204 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query1651 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 35 13 44 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0501 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 35 32 13 224 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0504 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32 35 7 224 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0903 ordered_query2352
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 32 7 44 3 6 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0906 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0454_1875 :
    rowColumnCheck integerGrams directData pair0454 1875 = true :=
  row_decoded_column integerGrams directData pair0454 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair1875 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair1875 7 13 39 42 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0454.permutations pair_query1875.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair1875 454 1875 204 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query1875 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 42 13 13 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0508 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 42 39 13 193 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0511 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 42 7 193 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0910 ordered_query2821
    mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 39 7 13 3 6 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0913 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0454_2110 :
    rowColumnCheck integerGrams directData pair0454 2110 = true :=
  row_decoded_column integerGrams directData pair0454 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair2110 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair2110 7 13 49 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0454.permutations pair_query2110.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair2110 454 2110 204 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query2110 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 52 13 29 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0518 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 52 49 13 209 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0521 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 49 52 7 209 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0920 ordered_query3491
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 49 7 29 3 6 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0923 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0454_2245 :
    rowColumnCheck integerGrams directData pair0454 2245 = true :=
  row_decoded_column integerGrams directData pair0454 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0454 pair2245 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0454
    pair2245 7 13 59 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0454.permutations pair_query2245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0454 pair2245 454 2245 204 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0454 pair_query2245 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 62 13 28 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0528 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 62 59 13 208 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0531 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 59 62 7 208 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0930 ordered_query4161
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 62 59 7 28 3 6 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0933 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0455_0009 :
    rowColumnCheck integerGrams directData pair0455 9 = true :=
  row_decoded_column integerGrams directData pair0455 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0455 pair0009 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0455
    pair0009 7 14 0 9 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0455.permutations pair_query0009.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0455 pair0009 455 9 76 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0455 pair_query0009 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 9 14 132 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query0469 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 0 14 200 2 27 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0478 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 9 7 200 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0610 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 0 7 132 2 26 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_04)

theorem coefficient_0455_0074 :
    rowColumnCheck integerGrams directData pair0455 74 = true :=
  row_decoded_column integerGrams directData pair0455 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0455 pair0074 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0455 pair0074 7 14 1 8 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0455.permutations
    pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData pair0455 pair0074 455 74 76 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0455
    pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 8 14 140 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0470 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    8 1 14 192 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0477 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 8 7 192 2 18 20 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0939 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    8 1 7 140 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0946 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
