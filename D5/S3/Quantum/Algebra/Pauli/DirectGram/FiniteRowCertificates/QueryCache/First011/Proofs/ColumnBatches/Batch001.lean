/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch001.coefficient_0684_1377
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0684_1377 :
    rowColumnCheck integerGrams directData pair0684 1377 = true :=
  row_decoded_column integerGrams directData pair0684 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0684 pair1377 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0684 pair1377 11 13 25 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0684.permutations
    pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData pair0684 pair1377 684 1377 140 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0684
    pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 27 13 110 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0762 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    27 25 13 226 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0764 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 27 11 226 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0896 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    27 25 11 110 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0898 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_0684_1650 :
    rowColumnCheck integerGrams directData pair0684 1650 = true :=
  row_decoded_column integerGrams directData pair0684 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0684 pair1650 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0684 pair1650 11 13 32 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0684.permutations
    pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData pair0684 pair1650 684 1650 140 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0684
    pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 34 13 108 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0769 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    34 32 13 224 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0771 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32 34 11 224 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0903 ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    34 32 11 108 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0905 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_0684_1874 :
    rowColumnCheck integerGrams directData pair0684 1874 = true :=
  row_decoded_column integerGrams directData pair0684 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0684 pair1874 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0684 pair1874 11 13 39 41 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0684.permutations
    pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData pair0684 pair1874 684 1874 140 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0684
    pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 41 13 77 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0776 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    41 39 13 193 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0778 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 41 11 193 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0910 ordered_query2758 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    41 39 11 77 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0912 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_0684_2109 :
    rowColumnCheck integerGrams directData pair0684 2109 = true :=
  row_decoded_column integerGrams directData pair0684 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0684 pair2109 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0684 pair2109 11 13 49 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0684.permutations
    pair_query2109.permutations (row_hnum_of_cached_queries integerGrams directData pair0684 pair2109 684 2109 140 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0684
    pair_query2109 holo_map140 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 49 51 13 93 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0786 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    51 49 13 209 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0788 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 49 51 11 209 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0920 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    51 49 11 93 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0922 ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_0684_2244 :
    rowColumnCheck integerGrams directData pair0684 2244 = true :=
  row_decoded_column integerGrams directData pair0684 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0684 pair2244 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0684 pair2244 11 13 59 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0684.permutations
    pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData pair0684 pair2244 684 2244 140 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0684
    pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 61 13 92 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0796 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    61 59 13 208 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0798 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 59 61 11 208 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0930 ordered_query4098 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    61 59 11 92 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0932 ordered_query3964 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_0685_0005 :
    rowColumnCheck integerGrams directData pair0685 5 = true :=
  row_decoded_column integerGrams directData pair0685 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0005 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0685 pair0005 11 14 0 5 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0685.permutations
    pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData pair0685 pair0005 685 5 12 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0685
    pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 5 14 196 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    5 0 14 200 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0742 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 5 11 200 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0938
    ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 0 11 196 2 26 0 28 1 1
    (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0943 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0685_0070 :
    rowColumnCheck integerGrams directData pair0685 70 = true :=
  row_decoded_column integerGrams directData pair0685 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0070 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692) +
    (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair0070 11 14 1 4 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0685.permutations pair_query0070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair0070 685 70 12 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0685 pair_query0070 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 4 14 204 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0738 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 1 14 192 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 4 11 192 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0279
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 1 11 204 2 25 8 28 (-1) (-1) 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_00)

theorem coefficient_0685_0138 :
    rowColumnCheck integerGrams directData pair0685 138 = true :=
  row_decoded_column integerGrams directData pair0685 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685 pair0138 11 14 2 7 0 0 0 0 0 pair_query0685.permutations pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0685 pair0138 685 138 12 2 13 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 7
    14 76 2 19 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 7 2 14 64 1 23 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0922 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 7 11 64 1 12 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 2 11 76 2 26 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_0685_0201 :
    rowColumnCheck integerGrams directData pair0685 201 = true :=
  row_decoded_column integerGrams directData pair0685 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685 pair0201 11 14 3 6 0 0 0 0 0 pair_query0685.permutations pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0685 pair0201 685 201 12 2 13 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 6
    14 68 1 13 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0542 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 6 3 14 72 2 23 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 6 11 72 2 18 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 3 11 68 1 32 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1283 (by decide +kernel) )) scalar065_10)

theorem coefficient_0685_0513 :
    rowColumnCheck integerGrams directData pair0685 513 = true :=
  row_decoded_column integerGrams directData pair0685 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0513 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685 pair0513 11 14 8 13 0 0 0 0 0 pair_query0685.permutations pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0685 pair0513 685 513 12 2 13 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8
    13 14 128 1 12 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 13 8 14 140 2 23 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0750 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 13 11 140 2 25 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 8 11 128 1 23 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0922 (by decide +kernel) )) scalar065_10)

theorem coefficient_0685_0570 :
    rowColumnCheck integerGrams directData pair0685 570 = true :=
  row_decoded_column integerGrams directData pair0685 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0570 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685 pair0570 11 14 9 12 0 0 0 0 0 pair_query0685.permutations pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0685 pair0570 685 570 12 2 13 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9
    12 14 136 1 32 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1283 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 12 9 14 132 2 21 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 12 11 132 2 26 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 9 11 136 1 13 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0614
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0542 (by decide +kernel) )) scalar065_10)

theorem coefficient_0685_0630 :
    rowColumnCheck integerGrams directData pair0685 630 = true :=
  row_decoded_column integerGrams directData pair0685 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0630 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0685 pair0630 11 14 10 15 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0685.permutations
    pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData pair0685 pair0630 685 630 12 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0685
    pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 15 14 8 1 32 33 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query0747 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 10 14 4 1 23 22 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0752 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0942 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 15 11 4 1 32 33 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0948
    ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 10 11 8 1 23 22 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0953 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0942
    (by decide +kernel) )) scalar056_11)

theorem coefficient_0685_0685 :
    rowColumnCheck integerGrams directData pair0685 685 = true :=
  row_decoded_column integerGrams directData pair0685 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair0685 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair0685 11 14 11 14 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0685.permutations pair_query0685.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair0685 685 685 12 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query0685 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 14 14 0 0 11 14 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0751 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 11 14 12 2 23 23
    28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 14 11 12 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0949 ordered_query0949
    mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 11 11 0 0 14 11 67 1 1 7166327799605917331454024960
    7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0952 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0949 (by decide +kernel) ))
    scalar056_15)

theorem coefficient_0685_1006 :
    rowColumnCheck integerGrams directData pair0685 1006 = true :=
  row_decoded_column integerGrams directData pair0685 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair1006 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair1006 11 14 17 20 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0685.permutations pair_query1006.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair1006 685 1006 12 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query1006 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 20 14 206 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0754 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 20 17 14 194 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0757 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 20 11 194 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0955 ordered_query1351
    mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 17 11 206 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0958 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0685_1335 :
    rowColumnCheck integerGrams directData pair0685 1335 = true :=
  row_decoded_column integerGrams directData pair0685 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair1335 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair1335 11 14 24 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0685.permutations pair_query1335.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair1335 685 1335 12 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query1335 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 27 14 238 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0761 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 27 24 14 226 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0764 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24 27 11 226 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1820
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 24 11 238 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0965 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0685_1615 :
    rowColumnCheck integerGrams directData pair0685 1615 = true :=
  row_decoded_column integerGrams directData pair0685 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair1615 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair1615 11 14 31 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0685.permutations pair_query1615.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair1615 685 1615 12 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query1615 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 34 14 236 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0768 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 34 31 14 224 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0771 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31 34 11 224 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0969 ordered_query2289
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 31 11 236 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0972 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0685_1846 :
    rowColumnCheck integerGrams directData pair0685 1846 = true :=
  row_decoded_column integerGrams directData pair0685 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair1846 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair1846 11 14 38 41 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0685.permutations pair_query1846.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair1846 685 1846 12 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query1846 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 41 14 205 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0775 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 41 38 14 193 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0778 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38 41 11 193 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0976 ordered_query2758
    mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 38 11 205 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0979 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0685_2091 :
    rowColumnCheck integerGrams directData pair0685 2091 = true :=
  row_decoded_column integerGrams directData pair0685 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair2091 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair2091 11 14 48 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0685.permutations pair_query2091.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair2091 685 2091 12 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query2091 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 51 14 221 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0785 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 51 48 14 209 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0788 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48 51 11 209 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0986 ordered_query3428
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 48 11 221 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0989 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0685_2236 :
    rowColumnCheck integerGrams directData pair0685 2236 = true :=
  row_decoded_column integerGrams directData pair0685 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0685 pair2236 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0685
    pair2236 11 14 58 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0685.permutations pair_query2236.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0685 pair2236 685 2236 12 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0685 pair_query2236 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 58 61 14 220 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0795 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 61 58 14 208 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0798 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 58 61 11 208 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0996 ordered_query4098
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 58 11 220 3 6 9 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0999 ordered_query3897 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_0686_0004 :
    rowColumnCheck integerGrams directData pair0686 4 = true :=
  row_decoded_column integerGrams directData pair0686 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair0004 11 15 0 4 0 0 0 0 0 pair_query0686.permutations pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair0004 686 4 4 1 13 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 4 15
    196 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0737 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 4 0 15 192 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 4 11 192 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 0 11 196 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0011 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_0071 :
    rowColumnCheck integerGrams directData pair0686 71 = true :=
  row_decoded_column integerGrams directData pair0686 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair0071 11 15 1 5 0 0 0 0 0 pair_query0686.permutations pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair0071 686 71 4 1 13 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 5
    15 204 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 5 1 15 200 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0742 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 5 11 200 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 1 11 204 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_0137 :
    rowColumnCheck integerGrams directData pair0686 137 = true :=
  row_decoded_column integerGrams directData pair0686 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair0137 11 15 2 6 0 0 0 0 0 pair_query0686.permutations pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair0137 686 137 4 1 13 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 6
    15 76 2 19 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 6 2 15 72 2 23 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 6 11 72 2 19 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 2 11 76 2 27 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_0202 :
    rowColumnCheck integerGrams directData pair0686 202 = true :=
  row_decoded_column integerGrams directData pair0686 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair0202 11 15 3 7 0 0 0 0 0 pair_query0686.permutations pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair0202 686 202 4 1 13 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 7
    15 68 1 13 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 7 3 15 64 1 23 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0923 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 7 11 64 1 13 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 3 11 68 1 33 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1323 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_0512 :
    rowColumnCheck integerGrams directData pair0686 512 = true :=
  row_decoded_column integerGrams directData pair0686 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0512 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair0512 11 15 8 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0686.permutations
    pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair0512 686 512 4 1 13 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 12 15 128 1 12 3 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0745 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 8 15 132 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0749 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 12 11 132 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1013
    ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 8 11 128 1 13 2 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1017 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0522
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0686_0571 :
    rowColumnCheck integerGrams directData pair0686 571 = true :=
  row_decoded_column integerGrams directData pair0686 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0571 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair0571 11 15 9 13 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0686.permutations
    pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair0571 686 571 4 1 13 11 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 13 15 136 1 32 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0746 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    13 9 15 140 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0750 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 13 11 140 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 9 11 136 1 33 22 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1018 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1342 (by decide +kernel) )) scalar065_13)

theorem coefficient_0686_0629 :
    rowColumnCheck integerGrams directData pair0686 629 = true :=
  row_decoded_column integerGrams directData pair0686 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0629 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair0629 11 15 10 14 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0686.permutations
    pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair0629 686 629 4 1 13 12 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 14 15 8 1 32 23 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0747 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    14 10 15 12 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0751 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 14 11 12 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1015
    ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 10 11 8 1 33 22 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1019 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1342
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0686_0686 :
    rowColumnCheck integerGrams directData pair0686 686 = true :=
  row_decoded_column integerGrams directData pair0686 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0686 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686
    pair0686 11 15 11 15 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0686.permutations pair_query0686.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0686 pair0686 686 686 4 1 13 13 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query0686 holo_map004 holo_dim1
    holo_nums1 entry_holo1_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 15 15 0 0 11 15 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 11 15 4 1 23 23 40
    1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0943
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 15 11 4 1 33 33 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1016 ordered_query1016
    mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1353 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 11 11 0 0 15 11 67 1 1 21570821950889853441101492190
    21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1016 (by decide +kernel) ))
    scalar065_14)

theorem coefficient_0686_0956 :
    rowColumnCheck integerGrams directData pair0686 956 = true :=
  row_decoded_column integerGrams directData pair0686 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair0956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair0956 11 15 16 20 0 0 0 0 0 pair_query0686.permutations pair_query0956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair0956 686 956 4 1 13 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query0956 holo_map004 holo_dim1 holo_nums1 entry_holo1_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 16
    20 15 198 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 20 16 15 194 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0757 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 16 20 11 194 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 16 11 198 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1025 ordered_query1083 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_1198 :
    rowColumnCheck integerGrams directData pair0686 1198 = true :=
  row_decoded_column integerGrams directData pair0686 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1198 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair1198 11 15 21 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0686.permutations
    pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair1198 686 1198 4 1 13 14 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 22 15 130 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0758 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    22 21 15 134 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0759 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 22 11 134 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1026
    ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 21 11 130 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1027 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0686_1292 :
    rowColumnCheck integerGrams directData pair0686 1292 = true :=
  row_decoded_column integerGrams directData pair0686 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair1292 11 15 23 27 0 0 0 0 0 pair_query0686.permutations pair_query1292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair1292 686 1292 4 1 13 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query1292 holo_map004 holo_dim1 holo_nums1 entry_holo1_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 23
    27 15 230 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 27 23 15 226 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0764 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 23 27 11 226 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 23 11 230 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1552 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_1499 :
    rowColumnCheck integerGrams directData pair0686 1499 = true :=
  row_decoded_column integerGrams directData pair0686 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1499 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair1499 11 15 28 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0686.permutations
    pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair1499 686 1499 4 1 13 15 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 29 15 162 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0765 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    29 28 15 166 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0766 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 29 11 166 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1033
    ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 28 11 162 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1034 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0686_1579 :
    rowColumnCheck integerGrams directData pair0686 1579 = true :=
  row_decoded_column integerGrams directData pair0686 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair1579 11 15 30 34 0 0 0 0 0 pair_query0686.permutations pair_query1579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair1579 686 1579 4 1 13 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query1579 holo_map004 holo_dim1 holo_nums1 entry_holo1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 30
    34 15 228 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 34 30 15 224 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0771 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 30 34 11 224 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 30 11 228 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1039 ordered_query2021 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_1751 :
    rowColumnCheck integerGrams directData pair0686 1751 = true :=
  row_decoded_column integerGrams directData pair0686 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1751 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair1751 11 15 35 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0686.permutations
    pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair1751 686 1751 4 1 13 16 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 36 15 160 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0772 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 36 35 15 164 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0773 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 36 11 164 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query1040 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    36 35 11 160 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1041 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0686_1817 :
    rowColumnCheck integerGrams directData pair0686 1817 = true :=
  row_decoded_column integerGrams directData pair0686 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair1817 11 15 37 41 0 0 0 0 0 pair_query0686.permutations pair_query1817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair1817 686 1817 4 1 13 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query1817 holo_map004 holo_dim1 holo_nums1 entry_holo1_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 37
    41 15 197 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0774 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 41 37 15 193 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0778 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 37 41 11 193 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query2758 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 37 11 197 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1046 ordered_query2490 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_1954 :
    rowColumnCheck integerGrams directData pair0686 1954 = true :=
  row_decoded_column integerGrams directData pair0686 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair1954 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair1954 11 15 42 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0686.permutations
    pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair1954 686 1954 4 1 13 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 43 15 129 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0779 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    43 42 15 133 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0780 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 43 11 133 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1047
    ordered_query2892 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 42 11 129 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1048 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0686_2072 :
    rowColumnCheck integerGrams directData pair0686 2072 = true :=
  row_decoded_column integerGrams directData pair0686 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair2072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair2072 11 15 47 51 0 0 0 0 0 pair_query0686.permutations pair_query2072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair2072 686 2072 4 1 13 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query2072 holo_map004 holo_dim1 holo_nums1 entry_holo1_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 47
    51 15 213 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 51 47 15 209 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0788 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 47 51 11 209 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query3428 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 47 11 213 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1056 ordered_query3160 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_2159 :
    rowColumnCheck integerGrams directData pair0686 2159 = true :=
  row_decoded_column integerGrams directData pair0686 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair2159 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair2159 11 15 52 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0686.permutations
    pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair2159 686 2159 4 1 13 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 53 15 145 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0789 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    53 52 15 149 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0790 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 53 11 149 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1057
    ordered_query3562 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 52 11 145 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1058 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0686_2227 :
    rowColumnCheck integerGrams directData pair0686 2227 = true :=
  row_decoded_column integerGrams directData pair0686 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair2227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0686 pair2227 11 15 57 61 0 0 0 0 0 pair_query0686.permutations pair_query2227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0686 pair2227 686 2227 4 1 13 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0686 pair_query2227 holo_map004 holo_dim1 holo_nums1 entry_holo1_0269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 57
    61 15 212 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0794 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 61 57 15 208 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0798 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 57 61 11 208 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query4098 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 57 11 212 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1066 ordered_query3830 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0686_2264 :
    rowColumnCheck integerGrams directData pair0686 2264 = true :=
  row_decoded_column integerGrams directData pair0686 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0686 pair2264 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0686 pair2264 11 15 62 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0686.permutations
    pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData pair0686 pair2264 686 2264 4 1 13 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0686
    pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 63 15 144 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0799 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 63 62 15 148 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0800 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 63 11 148 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query1067 ordered_query4232 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    63 62 11 144 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1068 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0687_0216 :
    rowColumnCheck integerGrams directData pair0687 216 = true :=
  row_decoded_column integerGrams directData pair0687 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0216 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687
    pair0216 11 16 3 21 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0687.permutations pair_query0216.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0687 pair0216 687 216 198 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0687 pair_query0216 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 21 16 68 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0740 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 3 16 130 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0758 ordered_query0217 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 3 21 11 130 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1075 ordered_query1418 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 3 11 68 1 4 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0163 (by decide +kernel) )) scalar036_02)

theorem coefficient_0687_0463 :
    rowColumnCheck integerGrams directData pair0687 463 = true :=
  row_decoded_column integerGrams directData pair0687 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0463 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687 pair0463 11 16 7 22 0 0 0 0 0 pair_query0687.permutations pair_query0463.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0687 pair0463 687 463 198 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0687 pair_query0463 holo_map198 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7
    22 16 64 1 23 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 22 7 16 134 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0759 ordered_query0485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 7 22 11 134 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1079 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 7 11 64 1 4 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0687_0519 :
    rowColumnCheck integerGrams directData pair0687 519 = true :=
  row_decoded_column integerGrams directData pair0687 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0519 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687
    pair0519 11 16 8 19 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0687.permutations pair_query0519.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0687 pair0519 687 519 198 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0687 pair_query0519 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 19 16 128 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0745 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 8 16 70 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0756 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 8 19 11 70 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1080 ordered_query1284 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 8 11 128 1 4 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0162 (by decide +kernel) )) scalar036_02)

theorem coefficient_0687_0576 :
    rowColumnCheck integerGrams directData pair0687 576 = true :=
  row_decoded_column integerGrams directData pair0687 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0576 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687 pair0576 11 16 9 18 0 0 0 0 0 pair_query0687.permutations pair_query0576.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0687 pair0576 687 576 198 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0687 pair_query0576 holo_map198 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9
    18 16 136 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 18 9 16 78 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0755 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 18 11 78 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1081 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 9 11 136 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_0687_0632 :
    rowColumnCheck integerGrams directData pair0687 632 = true :=
  row_decoded_column integerGrams directData pair0687 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0632 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687 pair0632 11 16 10 17 0 0 0 0 0 pair_query0687.permutations pair_query0632.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0687 pair0632 687 632 198 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0687 pair_query0632 holo_map198 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 17 16 8 1 32 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 17 10 16 206 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0754 ordered_query0686 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 10 17 11 206 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1082 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 10 11 8 1 4 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_0687_0687 :
    rowColumnCheck integerGrams directData pair0687 687 = true :=
  row_decoded_column integerGrams directData pair0687 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0687 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0687 pair0687 11 16 11 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0687.permutations
    pair_query0687.permutations (row_hnum_of_cached_queries integerGrams directData pair0687 pair0687 687 687 198 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0687
    pair_query0687 holo_map198 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 16 16 0 0 11 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0748 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0753 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 16 11 16 198 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0753 ordered_query0753 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 11 16 11 198 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1083 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 11 11 0 0 16 11 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1083 (by decide +kernel) )) scalar036_03)

theorem coefficient_0687_0905 :
    rowColumnCheck integerGrams directData pair0687 905 = true :=
  row_decoded_column integerGrams directData pair0687 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair0905 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687 pair0905 11 16 15 20 0 0 0 0 0 pair_query0687.permutations pair_query0905.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0687 pair0905 687 905 198 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0687 pair_query0905 holo_map198 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 20 16 4 1 23 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 20 15 16 194 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0757 ordered_query1021 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 15 20 11 194 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1087 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 15 11 4 1 4 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0687_1426 :
    rowColumnCheck integerGrams directData pair0687 1426 = true :=
  row_decoded_column integerGrams directData pair0687 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair1426 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687 pair1426 11 16 26 35 0 0 0 0 0 pair_query0687.permutations pair_query1426.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0687 pair1426 687 1426 198 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0687 pair_query1426 holo_map198 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26
    35 16 102 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0763 ordered_query2361 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 26 16 160 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query1758 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 26 35 11 160 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1098 ordered_query2356
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 35 26 11 102 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1107 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0687_1503 :
    rowColumnCheck integerGrams directData pair0687 1503 = true :=
  row_decoded_column integerGrams directData pair0687 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0687 pair1503 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0687 pair1503 11 16 28 33 0 0 0 0 0 pair_query0687.permutations pair_query1503.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0687 pair1503 687 1503 198 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0687 pair_query1503 holo_map198 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28
    33 16 162 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query2227 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 33 28 16 100 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0770 ordered_query1892 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 28 33 11 100 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1100 ordered_query2222
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 33 28 11 162 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1105 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0688_0152 :
    rowColumnCheck integerGrams directData pair0688 152 = true :=
  row_decoded_column integerGrams directData pair0688 pair0152 152 pair_query0152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688 pair0152 11 17 2 21 0 0 0 0 0 pair_query0688.permutations pair_query0152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0688 pair0152 688 152 206 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0688 pair_query0152 holo_map206 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2
    21 17 76 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 21 2 17 130 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 21 11 130 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 2 11 76 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0688_0403 :
    rowColumnCheck integerGrams directData pair0688 403 = true :=
  row_decoded_column integerGrams directData pair0688 pair0403 403 pair_query0403.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0403 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0688 pair0403 11 17 6 22 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0688.permutations
    pair_query0403.permutations (row_hnum_of_cached_queries integerGrams directData pair0688 pair0403 688 403 206 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0688
    pair_query0403 holo_map206 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 22 17 72 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    22 6 17 134 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0759 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 22 11 134 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1145
    ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 6 11 72 2 2 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1161 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0688_0518 :
    rowColumnCheck integerGrams directData pair0688 518 = true :=
  row_decoded_column integerGrams directData pair0688 pair0518 518 pair_query0518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0518 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688 pair0518 11 17 8 18 0 0 0 0 0 pair_query0688.permutations pair_query0518.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0688 pair0518 688 518 206 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0688 pair_query0518 holo_map206 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8
    18 17 128 1 12 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0504 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 18 8 17 78 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0755 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 8 18 11 78 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 8 11 128 1 34 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1362 (by decide +kernel) )) scalar065_10)

theorem coefficient_0688_0577 :
    rowColumnCheck integerGrams directData pair0688 577 = true :=
  row_decoded_column integerGrams directData pair0688 pair0577 577 pair_query0577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0577 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688
    pair0577 11 17 9 19 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0688.permutations pair_query0577.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0688 pair0577 688 577 206 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0688 pair_query0577
    holo_map206 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 19 17 136 1 32 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0746 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    19 9 17 70 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0756 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 19 11 70 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1148
    ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 9 11 136 1 24 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0982
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0688_0631 :
    rowColumnCheck integerGrams directData pair0688 631 = true :=
  row_decoded_column integerGrams directData pair0688 pair0631 631 pair_query0631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0631 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688 pair0631 11 17 10 16 0 0 0 0 0 pair_query0688.permutations pair_query0631.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0688 pair0631 688 631 206 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0688 pair_query0631 holo_map206 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 16 17 8 1 32 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 16 10 17 198 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 16 11 198 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1149 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 10 11 8 1 14 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) )) scalar065_10)

theorem coefficient_0688_0688 :
    rowColumnCheck integerGrams directData pair0688 688 = true :=
  row_decoded_column integerGrams directData pair0688 pair0688 688 pair_query0688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0688 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688
    pair0688 11 17 11 17 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0688.permutations pair_query0688.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0688 pair0688 688 688 206 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0688 pair_query0688 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 17 17 0 0 11 17 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17
    11 17 206 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0754 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 17 11 206 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1150
    ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 11 11 0 0 17 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1156 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1150 (by decide +kernel) )) scalar056_13)

theorem coefficient_0688_0853 :
    rowColumnCheck integerGrams directData pair0688 853 = true :=
  row_decoded_column integerGrams directData pair0688 pair0853 853 pair_query0853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair0853 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688
    pair0853 11 17 14 20 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0688.permutations pair_query0853.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0688 pair0853 688 853 206 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0688 pair_query0853
    holo_map206 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 20 17 12 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0751 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    20 14 17 194 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0757 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 20 11 194 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1153
    ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 14 11 12 2 2 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0688_1385 :
    rowColumnCheck integerGrams directData pair0688 1385 = true :=
  row_decoded_column integerGrams directData pair0688 pair1385 1385 pair_query1385.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair1385 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0688 pair1385 11 17 25 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0688.permutations
    pair_query1385.permutations (row_hnum_of_cached_queries integerGrams directData pair0688 pair1385 688 1385 206 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0688
    pair_query1385 holo_map206 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 35 17 110 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0762 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    35 25 17 160 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0772 ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 25 35 11 160 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1164 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 35 25 11 110 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1174 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0688_1502 :
    rowColumnCheck integerGrams directData pair0688 1502 = true :=
  row_decoded_column integerGrams directData pair0688 pair1502 1502 pair_query1502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0688 pair1502 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0688
    pair1502 11 17 28 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0688.permutations pair_query1502.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0688 pair1502 688 1502 206 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0688 pair_query1502 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 32 17 162 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0765 ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 28 17 108 3 4 15 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0769 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 32 11 108 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1167 ordered_query2155
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 28 11 162 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0689_0087 :
    rowColumnCheck integerGrams directData pair0689 87 = true :=
  row_decoded_column integerGrams directData pair0689 pair0087 87 pair_query0087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689 pair0087 11 18 1 21 0 0 0 0 0 pair_query0689.permutations pair_query0087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0689 pair0087 689 87 78 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0689 pair_query0087 holo_map078 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 21
    18 204 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 21 1 18 130 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 21 11 130 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1207 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 1 11 204 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0689_0342 :
    rowColumnCheck integerGrams directData pair0689 342 = true :=
  row_decoded_column integerGrams directData pair0689 pair0342 342 pair_query0342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0342 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689
    pair0342 11 18 5 22 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0689.permutations pair_query0342.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0689 pair0342 689 342 78 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0689 pair_query0342 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 22 18 200 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 5 18 134 3 5 4 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0759 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 22 11 134 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1211 ordered_query1485
    mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 5 11 200 2 2 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) )) scalar056_06)

theorem coefficient_0689_0517 :
    rowColumnCheck integerGrams directData pair0689 517 = true :=
  row_decoded_column integerGrams directData pair0689 pair0517 517 pair_query0517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0517 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689 pair0517 11 18 8 17 0 0 0 0 0 pair_query0689.permutations pair_query0517.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0689 pair0517 689 517 78 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0689 pair_query0517 holo_map078 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 17
    18 128 1 12 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 17 8 18 206 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0754 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 8 17 11 206 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1214 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 8 11 128 1 24 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) )) scalar065_10)

theorem coefficient_0689_0574 :
    rowColumnCheck integerGrams directData pair0689 574 = true :=
  row_decoded_column integerGrams directData pair0689 pair0574 574 pair_query0574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0574 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689 pair0574 11 18 9 16 0 0 0 0 0 pair_query0689.permutations pair_query0574.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0689 pair0574 689 574 78 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0689 pair_query0574 holo_map078 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 16
    18 136 1 32 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 16 9 18 198 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 16 11 198 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1215 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 9 11 136 1 14 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query0614
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) )) scalar065_10)

theorem coefficient_0689_0634 :
    rowColumnCheck integerGrams directData pair0689 634 = true :=
  row_decoded_column integerGrams directData pair0689 pair0634 634 pair_query0634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0634 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689
    pair0634 11 18 10 19 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0689.permutations pair_query0634.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0689 pair0634 689 634 78 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0689 pair_query0634 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 19 18 8 1 32 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0747 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 10 18 70 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0756 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 19 11 70 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1284 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 10 11 8 1 24 22 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0982 (by decide +kernel) )) scalar036_01)

theorem coefficient_0689_0689 :
    rowColumnCheck integerGrams directData pair0689 689 = true :=
  row_decoded_column integerGrams directData pair0689 pair0689 689 pair_query0689.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0689 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689
    pair0689 11 18 11 18 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0689.permutations pair_query0689.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0689 pair0689 689 689 78 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0689 pair_query0689 holo_map078 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 18 18 0 0 11 18 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 11 18 78 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0755 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 18 11 78 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1217 ordered_query1217 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 11 11 0 0 18 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1224 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1217 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0689_0800 :
    rowColumnCheck integerGrams directData pair0689 800 = true :=
  row_decoded_column integerGrams directData pair0689 pair0800 800 pair_query0800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair0800 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0689 pair0800 11 18 13 20 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0689.permutations
    pair_query0800.permutations (row_hnum_of_cached_queries integerGrams directData pair0689 pair0800 689 800 78 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0689
    pair_query0800 holo_map078 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 20 18 140 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    20 13 18 194 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0757 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 20 11 194 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1219 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    20 13 11 140 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1226 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0082 (by decide +kernel) )) scalar056_02)

theorem coefficient_0689_1343 :
    rowColumnCheck integerGrams directData pair0689 1343 = true :=
  row_decoded_column integerGrams directData pair0689 pair1343 1343 pair_query1343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair1343 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0689
    pair1343 11 18 24 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0689.permutations pair_query1343.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0689 pair1343 689 1343 78 3 4 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0689 pair_query1343 holo_map078
    holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 35 18 238 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0761 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 24 18 160 2 3 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0772 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 24 35 11 160 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1230
    ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 35 24 11 238 3 14 9
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1241 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0689_1501 :
    rowColumnCheck integerGrams directData pair0689 1501 = true :=
  row_decoded_column integerGrams directData pair0689 pair1501 1501 pair_query1501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0689 pair1501 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0689 pair1501 11 18 28 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0689.permutations
    pair_query1501.permutations (row_hnum_of_cached_queries integerGrams directData pair0689 pair1501 689 1501 78 3 4 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0689
    pair_query1501 holo_map078 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 31 18 162 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0765 ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    31 28 18 236 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0768 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 31 11 236 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1234 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    31 28 11 162 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1237 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0628 (by decide +kernel) )) scalar056_02)

theorem coefficient_0690_0021 :
    rowColumnCheck integerGrams directData pair0690 21 = true :=
  row_decoded_column integerGrams directData pair0690 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0021 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0690 pair0021 11 19 0 21 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0690.permutations
    pair_query0021.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair0021 690 21 70 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query0021 holo_map070 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 21 19 196 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    21 0 19 130 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0758 ordered_query0019 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 0 21 11 130 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1273
    ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 0 11 196 2 2 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1294 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0690_0280 :
    rowColumnCheck integerGrams directData pair0690 280 = true :=
  row_decoded_column integerGrams directData pair0690 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0280 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0690 pair0280 11 19 4 22 0 0 0 0 0 pair_query0690.permutations pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0690 pair0280 690 280 70 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0690 pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4
    22 19 192 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 22 4 19 134 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0759 ordered_query0287 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 4 22 11 134 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1277 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 4 11 192 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0279 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0690_0516 :
    rowColumnCheck integerGrams directData pair0690 516 = true :=
  row_decoded_column integerGrams directData pair0690 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0516 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0690 pair0516 11 19 8 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0690.permutations
    pair_query0516.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair0516 690 516 70 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query0516 holo_map070 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 16 19 128 1 12 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0745 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0484 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    16 8 19 198 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0753 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 8 16 11 198 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1281
    ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 8 11 128 1 14 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0562
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0690_0575 :
    rowColumnCheck integerGrams directData pair0690 575 = true :=
  row_decoded_column integerGrams directData pair0690 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0575 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0690 pair0575 11 19 9 17 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0690.permutations
    pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair0575 690 575 70 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 17 19 136 1 32 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0746 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1304 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 17 9 19 206 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0754 ordered_query0622 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 9 17 11 206 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1282 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 17 9 11 136 1 34 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1290 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1382 (by decide +kernel) )) scalar063_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
