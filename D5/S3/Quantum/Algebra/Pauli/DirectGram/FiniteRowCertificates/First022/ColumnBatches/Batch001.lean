/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch001.coefficient_1246_0167
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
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

theorem coefficient_1246_0167 :
    rowColumnCheck integerGrams directData pair1246 167 = true :=
  row_decoded_column integerGrams directData pair1246 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246 pair0167 22 25 2 36 0 0 0 0 0 pair_query1246.permutations pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1246 pair0167 1246 167 232 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    2 36 25 202 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 2 25 34 1 26 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 36 22 34 1 12 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1677 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 2 22 202 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1711 ordered_query0156 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1246_0416 :
    rowColumnCheck integerGrams directData pair1246 416 = true :=
  row_decoded_column integerGrams directData pair1246 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0416 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1246 pair0416 22 25 6 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1246.permutations
    pair_query0416.permutations (row_hnum_of_cached_queries integerGrams directData pair1246 pair0416 1246 416 232 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1246
    pair_query0416 holo_map232 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 35 25 206 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1480 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    35 6 25 38 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1509 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 35 22 38 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1681
    ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 6 22 206 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1710 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1246_0649 :
    rowColumnCheck integerGrams directData pair1246 649 = true :=
  row_decoded_column integerGrams directData pair1246 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0649 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246
    pair0649 22 25 10 34 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1246.permutations pair_query0649.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1246 pair0649 1246 649 232 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0649
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 34 25 142 3 13 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1484 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    34 10 25 102 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1508 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 10 34 22 102 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1685
    ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 10 22 142 3 14 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1709 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1246_0758 :
    rowColumnCheck integerGrams directData pair1246 758 = true :=
  row_decoded_column integerGrams directData pair1246 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246 pair0758 22 25 12 32 0 0 0 0 0 pair_query1246.permutations pair_query0758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1246 pair0758 1246 758 232 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0758 holo_map232 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 32 25 2 1 16 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 32 12 25 234 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1506 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 32 22 234 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1687 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 12 22 2 1 22 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1707 ordered_query0826
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) )) scalar065_10)

theorem coefficient_1246_0813 :
    rowColumnCheck integerGrams directData pair1246 813 = true :=
  row_decoded_column integerGrams directData pair1246 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0813 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1246 pair0813 22 25 13 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1246.permutations
    pair_query0813.permutations (row_hnum_of_cached_queries integerGrams directData pair1246 pair0813 1246 813 232 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1246
    pair_query0813 holo_map232 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 33 25 10 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1487 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    33 13 25 226 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1507 ordered_query0896 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 33 22 226 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1688 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    33 13 22 10 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1708 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) )) scalar056_02)

theorem coefficient_1246_0863 :
    rowColumnCheck integerGrams directData pair1246 863 = true :=
  row_decoded_column integerGrams directData pair1246 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246 pair0863 22 25 14 30 0 0 0 0 0 pair_query1246.permutations pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1246 pair0863 1246 863 232 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    14 30 25 138 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1488 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 14 25 98 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 30 22 98 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1689 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 14 22 138 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1705 ordered_query0960 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1246_0916 :
    rowColumnCheck integerGrams directData pair1246 916 = true :=
  row_decoded_column integerGrams directData pair1246 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0916 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246
    pair0916 22 25 15 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1246.permutations pair_query0916.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1246 pair0916 1246 916 232 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0916
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 31 25 130 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1489 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    31 15 25 106 3 15 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1505 ordered_query1030 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 15 31 22 106 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1690
    ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 15 22 130 2 22 4 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1706 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1246_1064 :
    rowColumnCheck integerGrams directData pair1246 1064 = true :=
  row_decoded_column integerGrams directData pair1246 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair1064 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246
    pair1064 22 25 18 29 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1246.permutations pair_query1064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1246 pair1064 1246 1064 232 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1246 pair_query1064
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 29 25 200 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1492 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    29 18 25 32 1 36 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1503 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 29 22 32 1 22 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1693 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 29 18 22 200 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1704 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1246_1246 :
    rowColumnCheck integerGrams directData pair1246 1246 = true :=
  row_decoded_column integerGrams directData pair1246 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair1246 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1246
    pair1246 22 25 22 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1246.permutations pair_query1246.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1246 pair1246 1246 1246 232 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1246 pair_query1246 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 25 25 0 0 22 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25
    22 25 232 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1499 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 25 22 232 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1697
    ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 22 22 0 0 25 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1697 (by decide +kernel) )) scalar056_13)

theorem coefficient_1247_0231 :
    rowColumnCheck integerGrams directData pair1247 231 = true :=
  row_decoded_column integerGrams directData pair1247 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247 pair0231 22 26 3 36 0 0 0 0 0 pair_query1247.permutations pair_query0231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1247 pair0231 1247 231 224 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0231 holo_map224 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    3 36 26 194 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 3 26 34 1 26 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 36 22 34 1 13 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1745 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 3 22 194 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1778 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1247_0476 :
    rowColumnCheck integerGrams directData pair1247 476 = true :=
  row_decoded_column integerGrams directData pair1247 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0476 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1247 pair0476 22 26 7 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1247.permutations
    pair_query0476.permutations (row_hnum_of_cached_queries integerGrams directData pair1247 pair0476 1247 476 224 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1247
    pair_query0476 holo_map224 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 35 26 198 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1481 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    35 7 26 38 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1509 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 35 22 38 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1749
    ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 7 22 198 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1777 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1247_0705 :
    rowColumnCheck integerGrams directData pair1247 705 = true :=
  row_decoded_column integerGrams directData pair1247 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0705 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247
    pair0705 22 26 11 34 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1247.permutations pair_query0705.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1247 pair0705 1247 705 224 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0705
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 34 26 134 3 13 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1485 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    34 11 26 102 2 23 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1508 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 11 34 22 102 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1753
    ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 11 22 134 3 14 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1776 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1247_0759 :
    rowColumnCheck integerGrams directData pair1247 759 = true :=
  row_decoded_column integerGrams directData pair1247 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247 pair0759 22 26 12 33 0 0 0 0 0 pair_query1247.permutations pair_query0759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1247 pair0759 1247 759 224 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0759 holo_map224 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 33 26 2 1 16 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 33 12 26 226 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1507 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 12 33 22 226 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1754 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 12 22 2 1 23 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query0826
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) )) scalar065_10)

theorem coefficient_1247_0812 :
    rowColumnCheck integerGrams directData pair1247 812 = true :=
  row_decoded_column integerGrams directData pair1247 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0812 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247
    pair0812 22 26 13 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1247.permutations pair_query0812.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1247 pair0812 1247 812 224 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0812
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 32 26 10 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1487 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    32 13 26 234 3 15 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1506 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 32 22 234 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1755
    ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 13 22 10 2 23 4 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1774 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1247_0864 :
    rowColumnCheck integerGrams directData pair1247 864 = true :=
  row_decoded_column integerGrams directData pair1247 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0864 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1247 pair0864 22 26 14 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1247.permutations
    pair_query0864.permutations (row_hnum_of_cached_queries integerGrams directData pair1247 pair0864 1247 864 224 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1247
    pair_query0864 holo_map224 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 31 26 138 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1488 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    31 14 26 106 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1505 ordered_query0964 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 14 31 22 106 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1756
    ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 31 14 22 138 2 23 4 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1773 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1247_0915 :
    rowColumnCheck integerGrams directData pair1247 915 = true :=
  row_decoded_column integerGrams directData pair1247 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0915 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247 pair0915 22 26 15 30 0 0 0 0 0 pair_query1247.permutations pair_query0915.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1247 pair0915 1247 915 224 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0915 holo_map224 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    15 30 26 130 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1489 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 15 26 98 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 30 22 98 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1757 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 15 22 130 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1772 ordered_query1027 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1247_1112 :
    rowColumnCheck integerGrams directData pair1247 1112 = true :=
  row_decoded_column integerGrams directData pair1247 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair1112 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247
    pair1112 22 26 19 29 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1247.permutations pair_query1112.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1247 pair1112 1247 1112 224 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1247 pair_query1112
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 29 26 192 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1493 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    29 19 26 32 1 36 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1503 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 29 22 32 1 23 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1761 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0946 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 29 19 22 192 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1771 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) )) scalar056_07)

theorem coefficient_1247_1247 :
    rowColumnCheck integerGrams directData pair1247 1247 = true :=
  row_decoded_column integerGrams directData pair1247 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair1247 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1247
    pair1247 22 26 22 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1247.permutations pair_query1247.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1247 pair1247 1247 1247 224 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1247 pair_query1247 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 26 26 0 0 22 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26
    22 26 224 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1500 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 26 22 224 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1764
    ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 22 22 0 0 26 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1764 (by decide +kernel) )) scalar056_13)

theorem coefficient_1248_0035 :
    rowColumnCheck integerGrams directData pair1248 35 = true :=
  row_decoded_column integerGrams directData pair1248 pair0035 35 pair_query0035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0035 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1248
    pair0035 22 27 0 35 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1248.permutations pair_query0035.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1248 pair0035 1248 35 100 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1248 pair_query0035 holo_map100 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 35 27 66 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query1474 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35 0 27 38 2 23 0 28 (-1)
    1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1509 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 35 22 38 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1809 ordered_query2367
    mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 0 22 66 2 23 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1844 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644 (by decide +kernel) )) scalar056_04)

theorem coefficient_1248_0294 :
    rowColumnCheck integerGrams directData pair1248 294 = true :=
  row_decoded_column integerGrams directData pair1248 pair0294 294 pair_query0294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1248 pair0294 22 27 4 36 0 0 0 0 0 pair_query1248.permutations pair_query0294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1248 pair0294 1248 294 100 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1248 pair_query0294 holo_map100 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 4 36 27 70 2 19 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 4 27 34 1 26 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 36 22 34 1 14 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 4 22 70 2 22 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1845 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1248_0530 :
    rowColumnCheck integerGrams directData pair1248 530 = true :=
  row_decoded_column integerGrams directData pair1248 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0530 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair0530 22 27 8 30 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1248.permutations
    pair_query0530.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair0530 1248 530 100 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query0530 holo_map100 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 30 27 6 2 19 24 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1482 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    30 8 27 98 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1504 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 30 22 98 2 19 24 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1817 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    30 8 22 6 2 21 8 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1839 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0596 (by decide +kernel) )) scalar056_12)

theorem coefficient_1248_0589 :
    rowColumnCheck integerGrams directData pair1248 589 = true :=
  row_decoded_column integerGrams directData pair1248 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0589 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair0589 22 27 9 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1248.permutations
    pair_query0589.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair0589 1248 589 100 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query0589 holo_map100 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 31 27 14 3 13 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1483 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    31 9 27 106 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1505 ordered_query0630 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 31 22 106 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1818 ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    31 9 22 14 3 15 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1840 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0275 (by decide +kernel) )) scalar063_02)

theorem coefficient_1248_0647 :
    rowColumnCheck integerGrams directData pair1248 647 = true :=
  row_decoded_column integerGrams directData pair1248 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0647 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair0647 22 27 10 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1248.permutations
    pair_query0647.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair0647 1248 647 100 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query0647 holo_map100 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 32 27 142 3 13 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1484 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    32 10 27 234 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1506 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 32 22 234 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1819 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    32 10 22 142 3 15 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1841 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0275 (by decide +kernel) )) scalar063_02)

theorem coefficient_1248_0704 :
    rowColumnCheck integerGrams directData pair1248 704 = true :=
  row_decoded_column integerGrams directData pair1248 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0704 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair0704 22 27 11 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1248.permutations
    pair_query0704.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair0704 1248 704 100 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query0704 holo_map100 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 33 27 134 3 13 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1485 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    33 11 27 226 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1507 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 33 22 226 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1820 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    33 11 22 134 3 15 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1842 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0275 (by decide +kernel) )) scalar063_02)

theorem coefficient_1248_0760 :
    rowColumnCheck integerGrams directData pair1248 760 = true :=
  row_decoded_column integerGrams directData pair1248 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1248 pair0760 22 27 12 34 0 0 0 0 0 pair_query1248.permutations pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1248 pair0760 1248 760 100 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1248 pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 12 34 27 2 1 16 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 34 12 27 102 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1508 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 34 22 102 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1821 ordered_query2300 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 12 22 2 1 24 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843
    ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )) scalar065_10)

theorem coefficient_1248_0964 :
    rowColumnCheck integerGrams directData pair1248 964 = true :=
  row_decoded_column integerGrams directData pair1248 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair0964 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1248 pair0964 22 27 16 28 0 0 0 0 0 pair_query1248.permutations pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1248 pair0964 1248 964 100 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1248 pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 16 28 27 64 1 14 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 28 16 27 36 2 27 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1502 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 28 22 36 2 21 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query1898
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 16 22 64 1 35 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1837 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) )) scalar065_10)

theorem coefficient_1248_1159 :
    rowColumnCheck integerGrams directData pair1248 1159 = true :=
  row_decoded_column integerGrams directData pair1248 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair1159 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1248 pair1159 22 27 20 29 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1248.permutations
    pair_query1159.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair1159 1248 1159 100 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query1159 holo_map100 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 29 27 68 1 34 35 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1494 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1395 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 20 27 32 1 36 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1503 ordered_query1367
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 29 22 32 1 24 26 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1829 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 20 22 68 1 25 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1838
    ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1024 (by decide +kernel) )) scalar056_11)

theorem coefficient_1248_1199 :
    rowColumnCheck integerGrams directData pair1248 1199 = true :=
  row_decoded_column integerGrams directData pair1248 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair1199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1248 pair1199 22 27 21 23 0 0 0 0 0 pair_query1248.permutations pair_query1199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1248 pair1199 1248 1199 100 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1248 pair_query1199 holo_map100 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 21 23 27 4 1 34 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 21 27 96 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 23 22 96 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1830 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 21 22 4 1 15 24 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1832 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1248_1248 :
    rowColumnCheck integerGrams directData pair1248 1248 = true :=
  row_decoded_column integerGrams directData pair1248 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair1248 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1248
    pair1248 22 27 22 27 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1248.permutations pair_query1248.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1248 pair1248 1248 1248 100 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1248 pair_query1248 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 27 27 0 0 22 27 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27
    22 27 100 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1501 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 27 22 100 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1831 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 27 22 22 0 0 27 22 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1831 (by decide +kernel) )) scalar056_15)

theorem coefficient_1248_1957 :
    rowColumnCheck integerGrams directData pair1248 1957 = true :=
  row_decoded_column integerGrams directData pair1248 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair1957 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair1957 22 27 42 46 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1248.permutations
    pair_query1957.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair1957 1248 1957 100 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query1957 holo_map100 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 42 46 27 7 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1516 ordered_query3109 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    46 42 27 99 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1520 ordered_query2841 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 42 46 22 99 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1851 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    46 42 22 7 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1855 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_1248_2162 :
    rowColumnCheck integerGrams directData pair1248 2162 = true :=
  row_decoded_column integerGrams directData pair1248 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair2162 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair2162 22 27 52 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1248.permutations
    pair_query2162.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair2162 1248 2162 100 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query2162 holo_map100 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 52 56 27 23 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1526 ordered_query3779 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    56 52 27 115 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1530 ordered_query3511 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 52 56 22 115 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1861 ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    56 52 22 23 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1865 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_1248_2267 :
    rowColumnCheck integerGrams directData pair1248 2267 = true :=
  row_decoded_column integerGrams directData pair1248 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1248 pair2267 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1248 pair2267 22 27 62 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1248.permutations
    pair_query2267.permutations (row_hnum_of_cached_queries integerGrams directData pair1248 pair2267 1248 2267 100 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1248
    pair_query2267 holo_map100 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 62 66 27 22 3 4 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1536 ordered_query4449 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 66 62 27 114 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1540 ordered_query4181 First066Data.first066_mixed_map114
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 62 66 22 114 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1871 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 66 62 22 22 3 5 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1875 ordered_query4176
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_02)

theorem coefficient_1249_0034 :
    rowColumnCheck integerGrams directData pair1249 34 = true :=
  row_decoded_column integerGrams directData pair1249 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0034 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1249 pair0034 22 28 0 34 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1249.permutations
    pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData pair1249 pair0034 1249 34 36 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1249
    pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 34 28 66 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1474 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    34 0 28 102 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1508 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 34 22 102 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1876
    ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 0 22 66 2 22 0 28 (-1) 1
    12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1910 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) )) scalar056_10)

theorem coefficient_1249_0288 :
    rowColumnCheck integerGrams directData pair1249 288 = true :=
  row_decoded_column integerGrams directData pair1249 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0288 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair0288 22 28 4 30 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1249.permutations pair_query0288.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair0288 1249 288 36 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0288 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 30 28 70 2 19 24 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1478 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30 4 28 98 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1504 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 30 22 98 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1880 ordered_query2032
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 4 22 70 2 21 8 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1906 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) )) scalar056_00)

theorem coefficient_1249_0351 :
    rowColumnCheck integerGrams directData pair1249 351 = true :=
  row_decoded_column integerGrams directData pair1249 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0351 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair0351 22 28 5 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1249.permutations pair_query0351.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair0351 1249 351 36 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0351 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 31 28 78 3 13 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1479 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 31 5 28 106 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1505 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 31 22 106 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1881 ordered_query2099
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 5 22 78 3 15 5 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1907 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) )) scalar063_01)

theorem coefficient_1249_0413 :
    rowColumnCheck integerGrams directData pair1249 413 = true :=
  row_decoded_column integerGrams directData pair1249 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0413 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair0413 22 28 6 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1249.permutations pair_query0413.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair0413 1249 413 36 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0413 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 32 28 206 3 13 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1480 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 32 6 28 234 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1506 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 32 22 234 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1882 ordered_query2166
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 6 22 206 3 15 5 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1908 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) )) scalar063_01)

theorem coefficient_1249_0474 :
    rowColumnCheck integerGrams directData pair1249 474 = true :=
  row_decoded_column integerGrams directData pair1249 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0474 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair0474 22 28 7 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1249.permutations pair_query0474.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair0474 1249 474 36 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0474 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 33 28 198 3 13 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1481 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 33 7 28 226 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1507 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 33 22 226 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1883 ordered_query2233
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 7 22 198 3 15 5 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1909 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) )) scalar063_01)

theorem coefficient_1249_0536 :
    rowColumnCheck integerGrams directData pair1249 536 = true :=
  row_decoded_column integerGrams directData pair1249 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249 pair0536 22 28 8 36 0 0 0 0 0 pair_query1249.permutations pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1249 pair0536 1249 536 36 2 12 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    8 36 28 6 2 19 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 8 28 34 1 26 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 36 22 34 1 15 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 8 22 6 2 22 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1912 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1249_0761 :
    rowColumnCheck integerGrams directData pair1249 761 = true :=
  row_decoded_column integerGrams directData pair1249 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249 pair0761 22 28 12 35 0 0 0 0 0 pair_query1249.permutations pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1249 pair0761 1249 761 36 2 12 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 35 28 2 1 16 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0675 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 35 12 28 38 2 23 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1509 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 35 22 38 2 18 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 12 22 2 1 25 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query0826
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1006 (by decide +kernel) )) scalar065_10)

theorem coefficient_1249_0963 :
    rowColumnCheck integerGrams directData pair1249 963 = true :=
  row_decoded_column integerGrams directData pair1249 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249 pair0963 22 28 16 27 0 0 0 0 0 pair_query1249.permutations pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1249 pair0963 1249 963 36 2 12 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 22 16 27 28 64 1 14 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 27 16 28 100 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1501 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 27 22 100 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query1831
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 16 22 64 1 25 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1903 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) )) scalar065_10)

theorem coefficient_1249_1153 :
    rowColumnCheck integerGrams directData pair1249 1153 = true :=
  row_decoded_column integerGrams directData pair1249 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249 pair1153 22 28 20 23 0 0 0 0 0 pair_query1249.permutations pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1249 pair1153 1249 1153 36 2 12 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 22 20 23 28 68 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 20 28 96 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 23 22 96 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1896 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 20 22 68 1 15 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1899 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1249_1205 :
    rowColumnCheck integerGrams directData pair1249 1205 = true :=
  row_decoded_column integerGrams directData pair1249 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1205 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1249 pair1205 22 28 21 29 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1249.permutations
    pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData pair1249 pair1205 1249 1205 36 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1249 pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 29 28 4 1 34 35 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1495 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1395 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 21 28 32 1 36 35 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1503 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 29 22 32 1 25 26 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1897 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 21 22 4 1 25 24 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1905
    ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1024 (by decide +kernel) )) scalar056_11)

theorem coefficient_1249_1249 :
    rowColumnCheck integerGrams directData pair1249 1249 = true :=
  row_decoded_column integerGrams directData pair1249 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1249 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair1249 22 28 22 28 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1249.permutations pair_query1249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair1249 1249 1249 36 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1249 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 28 28 0 0 22 28 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28
    22 28 36 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1502 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 28 22 36 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 28 22 22 0 0 28 22 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1898 (by decide +kernel) )) scalar056_15)

theorem coefficient_1249_1932 :
    rowColumnCheck integerGrams directData pair1249 1932 = true :=
  row_decoded_column integerGrams directData pair1249 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1932 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair1932 22 28 41 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1249.permutations pair_query1932.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair1932 1249 1932 36 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1932 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 41 46 28 71 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1515 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 46 41 28 99 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1520 ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 41 46 22 99 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1917 ordered_query3104
    mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 46 41 22 71 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1922 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1249_2147 :
    rowColumnCheck integerGrams directData pair1249 2147 = true :=
  row_decoded_column integerGrams directData pair1249 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair2147 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair2147 22 28 51 56 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1249.permutations pair_query2147.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair2147 1249 2147 36 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query2147 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 51 56 28 87 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1525 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 56 51 28 115 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1530 ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 51 56 22 115 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1927 ordered_query3774
    mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 56 51 22 87 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1932 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1249_2262 :
    rowColumnCheck integerGrams directData pair1249 2262 = true :=
  row_decoded_column integerGrams directData pair1249 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair2262 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1249
    pair2262 22 28 61 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1249.permutations pair_query2262.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1249 pair2262 1249 2262 36 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1249 pair_query2262 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 61 66 28 86 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1535 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 66
    61 28 114 3 5 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1540 ordered_query4115 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 61 66 22 114 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query1937 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 66 61 22 86 3 5 9 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1942 ordered_query4109 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1250_0030 :
    rowColumnCheck integerGrams directData pair1250 30 = true :=
  row_decoded_column integerGrams directData pair1250 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0030 22 29 0 30 0 0 0 0 0 pair_query1250.permutations pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0030 1250 30 32 1 16 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    0 30 29 66 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1474 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 0 29 98 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 30 22 98 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1943 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 0 22 66 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query0022 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0097 :
    rowColumnCheck integerGrams directData pair1250 97 = true :=
  row_decoded_column integerGrams directData pair1250 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0097 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0097 22 29 1 31 0 0 0 0 0 pair_query1250.permutations pair_query0097.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0097 1250 97 32 1 16 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0097 holo_map032 holo_dim1 holo_nums1 entry_holo1_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    1 31 29 74 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1475 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 31 1 29 106 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1505 ordered_query0096 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 31 22 106 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1944 ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 1 22 74 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1974 ordered_query0089 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0163 :
    rowColumnCheck integerGrams directData pair1250 163 = true :=
  row_decoded_column integerGrams directData pair1250 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0163 22 29 2 32 0 0 0 0 0 pair_query1250.permutations pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0163 1250 163 32 1 16 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    2 32 29 202 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 32 2 29 234 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1506 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 32 22 234 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 2 22 202 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1975 ordered_query0156 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0228 :
    rowColumnCheck integerGrams directData pair1250 228 = true :=
  row_decoded_column integerGrams directData pair1250 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0228 22 29 3 33 0 0 0 0 0 pair_query1250.permutations pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0228 1250 228 32 1 16 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    3 33 29 194 3 11 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 33 3 29 226 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1507 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 33 22 226 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 3 22 194 3 15 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1976 ordered_query0223 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0292 :
    rowColumnCheck integerGrams directData pair1250 292 = true :=
  row_decoded_column integerGrams directData pair1250 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0292 22 29 4 34 0 0 0 0 0 pair_query1250.permutations pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0292 1250 292 32 1 16 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    4 34 29 70 2 19 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 34 4 29 102 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1508 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 34 22 102 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 4 22 70 2 23 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1977 ordered_query0290
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0535 :
    rowColumnCheck integerGrams directData pair1250 535 = true :=
  row_decoded_column integerGrams directData pair1250 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0535 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0535 22 29 8 35 0 0 0 0 0 pair_query1250.permutations pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0535 1250 535 32 1 16 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0325 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    8 35 29 6 2 19 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 35 8 29 38 2 23 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1509 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 35 22 38 2 19 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 8 22 6 2 23 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1978 ordered_query0558 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0762 :
    rowColumnCheck integerGrams directData pair1250 762 = true :=
  row_decoded_column integerGrams directData pair1250 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0762 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair0762 22 29 12 36 0 0 0 0 0 pair_query1250.permutations pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair0762 1250 762 32 1 16 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 36 29 2 1 16 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0676 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 12 29 34 1 26 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 36 22 34 1 16 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0676 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 12 22 2 1 26 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1979 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1046 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_0959 :
    rowColumnCheck integerGrams directData pair1250 959 = true :=
  row_decoded_column integerGrams directData pair1250 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0959 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair0959 22 29 16 23 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1250.permutations
    pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair0959 1250 959 32 1 16 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 23 29 64 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1490 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 16 29 96 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1497 ordered_query1101
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 23 22 96 2 21 20 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1959 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 16 22 64 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1966
    ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_1250_1010 :
    rowColumnCheck integerGrams directData pair1250 1010 = true :=
  row_decoded_column integerGrams directData pair1250 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1010 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair1010 22 29 17 24 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1250.permutations
    pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair1010 1250 1010 32 1 16 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 24 29 72 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1491 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 24 17 29 104 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1498 ordered_query1168 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 24 22 104 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1960 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 24 17 22 72 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1967 ordered_query1161 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1250_1060 :
    rowColumnCheck integerGrams directData pair1250 1060 = true :=
  row_decoded_column integerGrams directData pair1250 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1060 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair1060 22 29 18 25 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1250.permutations
    pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair1060 1250 1060 32 1 16 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 25 29 200 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1492 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 25 18 29 232 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1499 ordered_query1235 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 25 22 232 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1961 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 25 18 22 200 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1968 ordered_query1228 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1250_1109 :
    rowColumnCheck integerGrams directData pair1250 1109 = true :=
  row_decoded_column integerGrams directData pair1250 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1109 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair1109 22 29 19 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1250.permutations
    pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair1109 1250 1109 32 1 16 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 26 29 192 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1493 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 26 19 29 224 3 17 16 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1500 ordered_query1302 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 26 22 224 3 15 14 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1962 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 26 19 22 192 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1969 ordered_query1295 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_1250_1157 :
    rowColumnCheck integerGrams directData pair1250 1157 = true :=
  row_decoded_column integerGrams directData pair1250 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1157 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair1157 22 29 20 27 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1250.permutations
    pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair1157 1250 1157 32 1 16 14 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1250
    pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 27 29 68 1 34 25 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1494 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    27 20 29 100 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1501 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 27 22 100 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1963 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 27 20 22 68 1 35 24 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1970 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1424 (by decide +kernel) )) scalar065_13)

theorem coefficient_1250_1204 :
    rowColumnCheck integerGrams directData pair1250 1204 = true :=
  row_decoded_column integerGrams directData pair1250 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1204 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair1204 22 29 21 28 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1250.permutations
    pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair1204 1250 1204 32 1 16 15 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1250
    pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 28 29 4 1 34 25 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1495 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    28 21 29 36 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1502 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 28 22 36 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1964 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 28 21 22 4 1 35 24 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1971 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1424 (by decide +kernel) )) scalar065_13)

theorem coefficient_1250_1250 :
    rowColumnCheck integerGrams directData pair1250 1250 = true :=
  row_decoded_column integerGrams directData pair1250 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1250 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250
    pair1250 22 29 22 29 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1250.permutations pair_query1250.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1250 pair1250 1250 1250 32 1 16 16 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1250 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 29 29 0 0 22 29 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29
    22 29 32 1 36 36 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1503 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1476 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 29 22 32 1 26 26 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query1965 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 29 22 22 0 0 29 22 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1965 (by decide +kernel) )) scalar065_14)

theorem coefficient_1250_1822 :
    rowColumnCheck integerGrams directData pair1250 1822 = true :=
  row_decoded_column integerGrams directData pair1250 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair1822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair1822 22 29 37 46 0 0 0 0 0 pair_query1250.permutations pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair1822 1250 1822 32 1 16 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 37 46 29 67 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query3111 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 46 37 29 99 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1520 ordered_query2508 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 37 46 22 99 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1980 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 46 37 22 67 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1989 ordered_query2501 mixed_map067
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_2003 :
    rowColumnCheck integerGrams directData pair1250 2003 = true :=
  row_decoded_column integerGrams directData pair1250 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2003 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair2003 22 29 44 45 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1250.permutations
    pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair2003 1250 2003 32 1 16 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0337 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 45 29 65 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1518 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 45 44 29 97 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1519 ordered_query2977
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 44 45 22 97 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1987 ordered_query3037 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 44 22 65 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1988
    ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1250_2077 :
    rowColumnCheck integerGrams directData pair1250 2077 = true :=
  row_decoded_column integerGrams directData pair1250 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair2077 22 29 47 56 0 0 0 0 0 pair_query1250.permutations pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair2077 1250 2077 32 1 16 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 47 56 29 83 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1521 ordered_query3781 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 56 47 29 115 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1530 ordered_query3178 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 47 56 22 115 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1990 ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 56 47 22 83 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1999 ordered_query3171 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_2188 :
    rowColumnCheck integerGrams directData pair1250 2188 = true :=
  row_decoded_column integerGrams directData pair1250 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2188 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair2188 22 29 54 55 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1250.permutations
    pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair2188 1250 2188 32 1 16 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0338 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 55 29 81 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1528 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 55 54 29 113 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1529 ordered_query3647
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 54 55 22 113 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1997 ordered_query3707 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 54 22 81 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1998
    ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1250_2232 :
    rowColumnCheck integerGrams directData pair1250 2232 = true :=
  row_decoded_column integerGrams directData pair1250 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1250 pair2232 22 29 57 66 0 0 0 0 0 pair_query1250.permutations pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1250 pair2232 1250 2232 32 1 16 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1250 pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 57 66 29 82 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query4451 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 66 57 29 114 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1540 ordered_query3848 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 57 66 22 114 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2000 ordered_query4444
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 66 57 22 82 3 5 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2009 ordered_query3841 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1250_2273 :
    rowColumnCheck integerGrams directData pair1250 2273 = true :=
  row_decoded_column integerGrams directData pair1250 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair2273 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1250 pair2273 22 29 64 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1250.permutations
    pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData pair1250 pair2273 1250 2273 32 1 16 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1250 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 65 29 80 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1538 ordered_query4384 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 65 64 29 112 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1539 ordered_query4317
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 64 65 22 112 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2007 ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 65 64 22 80 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2008
    ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1251_0029 :
    rowColumnCheck integerGrams directData pair1251 29 = true :=
  row_decoded_column integerGrams directData pair1251 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0029 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair0029 22 30 0 29 0 0 0 0 0 pair_query1251.permutations pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair0029 1251 29 98 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    0 29 30 66 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1474 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 0 30 32 1 36 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 29 22 32 1 10 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 0 22 66 2 24 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2039 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_0286 :
    rowColumnCheck integerGrams directData pair1251 286 = true :=
  row_decoded_column integerGrams directData pair1251 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0286 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251
    pair0286 22 30 4 28 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1251.permutations pair_query0286.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1251 pair0286 1251 286 98 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0286
    holo_map098 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 28 30 70 2 19 21 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query1478 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    28 4 30 36 2 27 1 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1502 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 28 22 36 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query2014 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 28 4 22 70 2 24 8 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2038 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_08)

theorem coefficient_1251_0527 :
    rowColumnCheck integerGrams directData pair1251 527 = true :=
  row_decoded_column integerGrams directData pair1251 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0527 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1251 pair0527 22 30 8 27 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1251.permutations
    pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData pair1251 pair0527 1251 527 98 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1251
    pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 27 30 6 2 19 21 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1482 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    27 8 30 100 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1501 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 27 22 100 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2018 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 27 8 22 6 2 24 8 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2037 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_03)

theorem coefficient_1251_0749 :
    rowColumnCheck integerGrams directData pair1251 749 = true :=
  row_decoded_column integerGrams directData pair1251 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0749 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair0749 22 30 12 23 0 0 0 0 0 pair_query1251.permutations pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair0749 1251 749 98 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 23 30 2 1 16 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0660 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 12 30 96 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 23 22 96 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2022 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 12 22 2 1 30 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1206 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
