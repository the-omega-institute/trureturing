/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch003.coefficient_1163_0405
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1163_0405 :
    rowColumnCheck integerGrams directData pair1163 405 = true :=
  row_decoded_column integerGrams directData pair1163 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0405 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163
    pair0405 20 33 6 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1163.permutations pair_query0405.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1163 pair0405 1163 405 166 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1163 pair_query0405
    holo_map166 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 24 33 138 2 11 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1346 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    24 6 33 44 3 17 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1364 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 24 20 44 3 10 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2217
    ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 6 20 138 2 27 2 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2235 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1163_0464 :
    rowColumnCheck integerGrams directData pair1163 464 = true :=
  row_decoded_column integerGrams directData pair1163 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163 pair0464 20 33 7 23 0 0 0 0 0 pair_query1163.permutations pair_query0464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1163 pair0464 1163 464 166 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1163 pair_query0464 holo_map166 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    7 23 33 130 2 11 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1347 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 7 33 36 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 23 20 36 2 13 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2218 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 7 20 130 2 25 2 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2234 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_1163_0700 :
    rowColumnCheck integerGrams directData pair1163 700 = true :=
  row_decoded_column integerGrams directData pair1163 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0700 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163
    pair0700 20 33 11 29 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1163.permutations pair_query0700.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1163 pair0700 1163 700 166 3 8 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1163 pair_query0700 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 29 33 194 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1351 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 11 33 100 2 26 4 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1369 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 29 20 100 2 13 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2222
    ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 11 20 194 3 16 5
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2240 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1163_0913 :
    rowColumnCheck integerGrams directData pair1163 913 = true :=
  row_decoded_column integerGrams directData pair1163 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair0913 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1163 pair0913 20 33 15 28 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1163.permutations
    pair_query0913.permutations (row_hnum_of_cached_queries integerGrams directData pair1163 pair0913 1163 913 166 3 8 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1163
    pair_query0913 holo_map166 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 28 33 198 3 12 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1355 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    28 15 33 96 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1368 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 28 20 96 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2226 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 28 15 20 198 3 16 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2239 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_1163_1117 :
    rowColumnCheck integerGrams directData pair1163 1117 = true :=
  row_decoded_column integerGrams directData pair1163 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair1117 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163
    pair1117 20 33 19 34 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1163.permutations pair_query1117.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1163 pair1117 1163 1117 166 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1163 pair_query1117
    holo_map166 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 34 33 132 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1359 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    34 19 33 34 1 24 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1374 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 34 20 34 1 33 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2230 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 34 19 20 132 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2245 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) )) scalar056_07)

theorem coefficient_1163_1163 :
    rowColumnCheck integerGrams directData pair1163 1163 = true :=
  row_decoded_column integerGrams directData pair1163 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1163 pair1163 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1163
    pair1163 20 33 20 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1163.permutations pair_query1163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1163 pair1163 1163 1163 166 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1163 pair_query1163 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 33 33 0 0 20 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33
    20 33 166 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1373 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 33 20 166 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2231
    ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 20 20 0 0 33 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2231 (by decide +kernel) )) scalar056_13)

theorem coefficient_1164_0023 :
    rowColumnCheck integerGrams directData pair1164 23 = true :=
  row_decoded_column integerGrams directData pair1164 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0023 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0023 20 34 0 23 0 0 0 0 0 pair_query1164.permutations pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0023 1164 23 34 1 14 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    0 23 34 6 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1340 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 23 0 34 36 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 23 20 36 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2278 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 0 20 6 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2301 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0090 :
    rowColumnCheck integerGrams directData pair1164 90 = true :=
  row_decoded_column integerGrams directData pair1164 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0090 20 34 1 24 0 0 0 0 0 pair_query1164.permutations pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0090 1164 90 34 1 14 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    1 24 34 14 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 24 1 34 44 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1364 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 24 20 44 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2279 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 1 20 14 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2302 ordered_query0087 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0156 :
    rowColumnCheck integerGrams directData pair1164 156 = true :=
  row_decoded_column integerGrams directData pair1164 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0156 20 34 2 25 0 0 0 0 0 pair_query1164.permutations pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0156 1164 156 34 1 14 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    2 25 34 142 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 25 2 34 172 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1365 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 25 20 172 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 2 20 142 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2303 ordered_query0154 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0221 :
    rowColumnCheck integerGrams directData pair1164 221 = true :=
  row_decoded_column integerGrams directData pair1164 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0221 20 34 3 26 0 0 0 0 0 pair_query1164.permutations pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0221 1164 221 34 1 14 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    3 26 34 134 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 26 3 34 164 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1366 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 26 20 164 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2281 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 3 20 134 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2304 ordered_query0221 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0285 :
    rowColumnCheck integerGrams directData pair1164 285 = true :=
  row_decoded_column integerGrams directData pair1164 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0285 20 34 4 27 0 0 0 0 0 pair_query1164.permutations pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0285 1164 285 34 1 14 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 27 34 2 1 14 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 4 34 32 1 34 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 27 20 32 1 14 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2282 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 4 20 2 1 34 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2305 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0528 :
    rowColumnCheck integerGrams directData pair1164 528 = true :=
  row_decoded_column integerGrams directData pair1164 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0528 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0528 20 34 8 28 0 0 0 0 0 pair_query1164.permutations pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0528 1164 528 34 1 14 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    8 28 34 66 2 19 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 28 8 34 96 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 28 20 96 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2286 ordered_query1896
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 8 20 66 2 27 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2306 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0755 :
    rowColumnCheck integerGrams directData pair1164 755 = true :=
  row_decoded_column integerGrams directData pair1164 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0755 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair0755 20 34 12 29 0 0 0 0 0 pair_query1164.permutations pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair0755 1164 755 34 1 14 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    12 29 34 70 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 29 12 34 100 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1369 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 29 20 100 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2290 ordered_query1963
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 12 20 70 2 26 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2307 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_0966 :
    rowColumnCheck integerGrams directData pair1164 966 = true :=
  row_decoded_column integerGrams directData pair1164 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair0966 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair0966 20 34 16 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1164.permutations
    pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair0966 1164 966 34 1 14 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 30 34 4 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1356 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 16 34 38 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1370 ordered_query1106 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 30 20 38 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2294 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 30 16 20 4 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2308 ordered_query1092 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1164_1017 :
    rowColumnCheck integerGrams directData pair1164 1017 = true :=
  row_decoded_column integerGrams directData pair1164 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1017 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair1017 20 34 17 31 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1164.permutations
    pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair1017 1164 1017 34 1 14 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 31 34 12 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1357 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 31 17 34 46 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1371 ordered_query1173 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 31 20 46 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2295 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 31 17 20 12 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2309 ordered_query1159 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1164_1067 :
    rowColumnCheck integerGrams directData pair1164 1067 = true :=
  row_decoded_column integerGrams directData pair1164 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1067 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair1067 20 34 18 32 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1164.permutations
    pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair1067 1164 1067 34 1 14 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 32 34 140 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1358 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 32 18 34 174 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1372 ordered_query1240 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 32 20 174 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2296 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 32 18 20 140 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2310 ordered_query1226 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1164_1116 :
    rowColumnCheck integerGrams directData pair1164 1116 = true :=
  row_decoded_column integerGrams directData pair1164 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1116 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair1116 20 34 19 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1164.permutations
    pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair1116 1164 1116 34 1 14 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 33 34 132 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1359 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 33 19 34 166 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1373 ordered_query1307 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 33 20 166 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2297 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 33 19 20 132 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2311 ordered_query1293 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1164_1164 :
    rowColumnCheck integerGrams directData pair1164 1164 = true :=
  row_decoded_column integerGrams directData pair1164 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1164 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164
    pair1164 20 34 20 34 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1164.permutations pair_query1164.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1164 pair1164 1164 1164 34 1 14 14 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query1164 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 34 34 0 0 20 34 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34
    20 34 34 1 24 24 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1374 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 34 20 34 1 34 34 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2298 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1394 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 34 20 20 0 0 34 20 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2298 (by decide +kernel) )) scalar065_14)

theorem coefficient_1164_1211 :
    rowColumnCheck integerGrams directData pair1164 1211 = true :=
  row_decoded_column integerGrams directData pair1164 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1211 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair1211 20 34 21 35 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1164.permutations
    pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair1211 1164 1211 34 1 14 15 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1164
    pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 35 34 64 1 34 26 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1361 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    35 21 34 98 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1375 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 35 20 98 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2299
    ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 21 20 64 1 36 24 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2313 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1464
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1164_1257 :
    rowColumnCheck integerGrams directData pair1164 1257 = true :=
  row_decoded_column integerGrams directData pair1164 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1257 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair1257 20 34 22 36 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1164.permutations
    pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair1257 1164 1257 34 1 14 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1164
    pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 36 34 68 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1362 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    36 22 34 102 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1376 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 36 20 102 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2300
    ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 22 20 68 1 26 34 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2314 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1074
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1164_1821 :
    rowColumnCheck integerGrams directData pair1164 1821 = true :=
  row_decoded_column integerGrams directData pair1164 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair1821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair1821 20 34 37 45 0 0 0 0 0 pair_query1164.permutations pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair1821 1164 1821 34 1 14 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 37 45 34 7 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1377 ordered_query3049 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 45 37 34 37 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1385 ordered_query2513 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 37 45 20 37 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2315 ordered_query3035
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 45 37 20 7 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2323 ordered_query2499 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_2004 :
    rowColumnCheck integerGrams directData pair1164 2004 = true :=
  row_decoded_column integerGrams directData pair1164 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair2004 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair2004 20 34 44 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1164.permutations
    pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair2004 1164 2004 34 1 14 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 46 34 5 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1384 ordered_query3116 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 46 44 34 39 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1386 ordered_query2982 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 44 46 20 39 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2322 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 46 44 20 5 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2324 ordered_query2968 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1164_2076 :
    rowColumnCheck integerGrams directData pair1164 2076 = true :=
  row_decoded_column integerGrams directData pair1164 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair2076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair2076 20 34 47 55 0 0 0 0 0 pair_query1164.permutations pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair2076 1164 2076 34 1 14 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 47 55 34 23 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query3719 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 47 34 53 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1395 ordered_query3183 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 47 55 20 53 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2325 ordered_query3705
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 55 47 20 23 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2333 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_2189 :
    rowColumnCheck integerGrams directData pair1164 2189 = true :=
  row_decoded_column integerGrams directData pair1164 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair2189 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair2189 20 34 54 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1164.permutations
    pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair2189 1164 2189 34 1 14 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 56 34 21 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1394 ordered_query3786 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 54 34 55 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1396 ordered_query3652 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 54 56 20 55 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2332 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 56 54 20 21 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2334 ordered_query3638 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1164_2231 :
    rowColumnCheck integerGrams directData pair1164 2231 = true :=
  row_decoded_column integerGrams directData pair1164 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair2231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1164 pair2231 20 34 57 65 0 0 0 0 0 pair_query1164.permutations pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1164 pair2231 1164 2231 34 1 14 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1164 pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 57 65 34 22 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query4389 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 65 57 34 52 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1405 ordered_query3853 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 57 65 20 52 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2335 ordered_query4375
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 65 57 20 22 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2343 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1164_2274 :
    rowColumnCheck integerGrams directData pair1164 2274 = true :=
  row_decoded_column integerGrams directData pair1164 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1164 pair2274 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1164 pair2274 20 34 64 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1164.permutations
    pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData pair1164 pair2274 1164 2274 34 1 14 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1164 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64 66 34 20 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1404 ordered_query4456 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 66 64 34 54 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1406 ordered_query4322
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 64 66 20 54 3 6 13 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2342 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 66 64 20 20 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2344
    ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1165_0029 :
    rowColumnCheck integerGrams directData pair1165 29 = true :=
  row_decoded_column integerGrams directData pair1165 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0029 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1165 pair0029 20 35 0 29 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1165.permutations
    pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData pair1165 pair0029 1165 29 98 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1165
    pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 29 35 6 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1340 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    29 0 35 100 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1369 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 29 20 100 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 29 0 20 6 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2374 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_1165_0286 :
    rowColumnCheck integerGrams directData pair1165 286 = true :=
  row_decoded_column integerGrams directData pair1165 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0286 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165 pair0286 20 35 4 28 0 0 0 0 0 pair_query1165.permutations pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1165 pair0286 1165 286 98 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    4 28 35 2 1 14 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 28 4 35 96 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1368 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 28 20 96 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query1896
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 4 20 2 1 35 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) )) scalar065_10)

theorem coefficient_1165_0527 :
    rowColumnCheck integerGrams directData pair1165 527 = true :=
  row_decoded_column integerGrams directData pair1165 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0527 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165 pair0527 20 35 8 27 0 0 0 0 0 pair_query1165.permutations pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1165 pair0527 1165 527 98 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    8 27 35 66 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 8 35 32 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 27 20 32 1 15 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 8 20 66 2 26 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1165_0749 :
    rowColumnCheck integerGrams directData pair1165 749 = true :=
  row_decoded_column integerGrams directData pair1165 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0749 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair0749 20 35 12 23 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1165.permutations pair_query0749.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair0749 1165 749 98 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0749 holo_map098
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 23 35 70 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1352 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23 12 35 36 2 25 9 28
    (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1363 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 23 20 36 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2357
    ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 12 20 70 2 25 9 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2368 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1165_0804 :
    rowColumnCheck integerGrams directData pair1165 804 = true :=
  row_decoded_column integerGrams directData pair1165 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0804 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair0804 20 35 13 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1165.permutations pair_query0804.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair0804 1165 804 98 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0804 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 24 35 78 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1353 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24 13 35 44 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1364 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 24 20 44 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2358 ordered_query1628
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 24 13 20 78 3 17 6 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2369 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_1165_0858 :
    rowColumnCheck integerGrams directData pair1165 858 = true :=
  row_decoded_column integerGrams directData pair1165 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0858 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair0858 20 35 14 25 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1165.permutations pair_query0858.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair0858 1165 858 98 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0858 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 25 35 206 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1354 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 14 35 172 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1365 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 25 20 172 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2359 ordered_query1695
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 14 20 206 3 17 6 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2370 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1165_0911 :
    rowColumnCheck integerGrams directData pair1165 911 = true :=
  row_decoded_column integerGrams directData pair1165 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0911 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair0911 20 35 15 26 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1165.permutations pair_query0911.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair0911 1165 911 98 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0911 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 26 35 198 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1355 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 15 35 164 3 17 6 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1366 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 26 20 164 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2360 ordered_query1762
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 15 20 198 3 17 6 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2371 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1165_0972 :
    rowColumnCheck integerGrams directData pair1165 972 = true :=
  row_decoded_column integerGrams directData pair1165 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0972 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165 pair0972 20 35 16 36 0 0 0 0 0 pair_query1165.permutations pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1165 pair0972 1165 972 98 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 16 36 35 4 1 14 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 36 16 35 102 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1376 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 36 20 102 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query2432 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 16 20 4 1 26 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381
    ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) )) scalar065_10)

theorem coefficient_1165_1165 :
    rowColumnCheck integerGrams directData pair1165 1165 = true :=
  row_decoded_column integerGrams directData pair1165 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1165 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair1165 20 35 20 35 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1165.permutations pair_query1165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair1165 1165 1165 98 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1165 holo_map098
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 35 35 0 0 20 35 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35
    20 35 98 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1375 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 35 20 98 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2365
    ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 20 20 0 0 35 20 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2380 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2365 (by decide +kernel) )) scalar056_15)

theorem coefficient_1165_1210 :
    rowColumnCheck integerGrams directData pair1165 1210 = true :=
  row_decoded_column integerGrams directData pair1165 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1210 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1165 pair1210 20 35 21 34 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1165.permutations
    pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData pair1165 pair1210 1165 1210 98 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1165
    pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 34 35 64 1 34 36 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1361 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1396 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 21 35 34 1 24 25 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1374 ordered_query1442
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 34 20 34 1 35 34 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2366 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 21 20 64 1 26 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2379
    ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) )) scalar056_11)

theorem coefficient_1165_1251 :
    rowColumnCheck integerGrams directData pair1165 1251 = true :=
  row_decoded_column integerGrams directData pair1165 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165 pair1251 20 35 22 30 0 0 0 0 0 pair_query1165.permutations pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1165 pair1251 1165 1251 98 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 22 30 35 68 1 24 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 22 35 38 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 30 20 38 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2367 ordered_query2030 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 22 20 68 1 16 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2375 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1165_1980 :
    rowColumnCheck integerGrams directData pair1165 1980 = true :=
  row_decoded_column integerGrams directData pair1165 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1980 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair1980 20 35 43 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1165.permutations pair_query1980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair1980 1165 1980 98 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1980 holo_map098
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 43 45 35 71 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1383 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 45 43 35 37 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1385 ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 43 45 20 37 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2388
    ordered_query3035 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 43 20 71 3 6 10 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2390 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1165_2175 :
    rowColumnCheck integerGrams directData pair1165 2175 = true :=
  row_decoded_column integerGrams directData pair1165 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair2175 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair2175 20 35 53 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1165.permutations pair_query2175.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair2175 1165 2175 98 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query2175 holo_map098
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 53 55 35 87 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1393 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 55 53 35 53 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1395 ordered_query3586 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 53 55 20 53 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2398
    ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 53 20 87 3 6 10 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2400 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1165_2270 :
    rowColumnCheck integerGrams directData pair1165 2270 = true :=
  row_decoded_column integerGrams directData pair1165 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair2270 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1165
    pair2270 20 35 63 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1165.permutations pair_query2270.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1165 pair2270 1165 2270 98 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1165 pair_query2270 holo_map098
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 63 65 35 86 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1403 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 65
    63 35 52 3 6 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1405 ordered_query4256 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 63 65 20 52 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2408 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 65 63 20 86 3 6 10 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2410 ordered_query4241 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_1166_0028 :
    rowColumnCheck integerGrams directData pair1166 28 = true :=
  row_decoded_column integerGrams directData pair1166 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0028 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1166
    pair0028 20 36 0 28 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1166.permutations pair_query0028.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1166 pair0028 1166 28 102 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0028 holo_map102 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 28 36 6 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1340
    ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 0 36 96 2 27 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1368 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 28 20 96 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2412
    ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 0 20 6 2 27 0 28 1
    1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2440 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1166_0287 :
    rowColumnCheck integerGrams directData pair1166 287 = true :=
  row_decoded_column integerGrams directData pair1166 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0287 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1166 pair0287 20 36 4 29 0 0 0 0 0 pair_query1166.permutations pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1166 pair0287 1166 287 102 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 4 29 36 2 1 14 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 29 4 36 100 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1369 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 29 20 100 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2416 ordered_query1963
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 4 20 2 1 36 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1166_0523 :
    rowColumnCheck integerGrams directData pair1166 523 = true :=
  row_decoded_column integerGrams directData pair1166 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0523 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair0523 20 36 8 23 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1166.permutations
    pair_query0523.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair0523 1166 523 102 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query0523 holo_map102 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 23 36 66 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1348 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    23 8 36 36 2 25 8 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1363 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 23 20 36 2 19 20 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2420 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 23 8 20 66 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2435 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_1166_0582 :
    rowColumnCheck integerGrams directData pair1166 582 = true :=
  row_decoded_column integerGrams directData pair1166 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0582 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair0582 20 36 9 24 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1166.permutations
    pair_query0582.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair0582 1166 582 102 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query0582 holo_map102 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 24 36 74 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1349 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    24 9 36 44 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1364 ordered_query0639 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 9 24 20 44 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2421
    ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 9 20 74 3 17 5 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2436 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1166_0640 :
    rowColumnCheck integerGrams directData pair1166 640 = true :=
  row_decoded_column integerGrams directData pair1166 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0640 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair0640 20 36 10 25 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1166.permutations
    pair_query0640.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair0640 1166 640 102 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query0640 holo_map102 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 25 36 202 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1350 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    25 10 36 172 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1365 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 25 20 172 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2422
    ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 10 20 202 3 17 5 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2437 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1166_0697 :
    rowColumnCheck integerGrams directData pair1166 697 = true :=
  row_decoded_column integerGrams directData pair1166 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0697 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair0697 20 36 11 26 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1166.permutations
    pair_query0697.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair0697 1166 697 102 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query0697 holo_map102 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 26 36 194 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1351 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    26 11 36 164 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1366 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 26 20 164 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2423
    ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 11 20 194 3 17 5 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2438 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1166_0753 :
    rowColumnCheck integerGrams directData pair1166 753 = true :=
  row_decoded_column integerGrams directData pair1166 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0753 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1166 pair0753 20 36 12 27 0 0 0 0 0 pair_query1166.permutations pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1166 pair0753 1166 753 102 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 12 27 36 70 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 27 12 36 32 1 34 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 27 20 32 1 16 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2424 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 12 20 70 2 27 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2439 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1166_0971 :
    rowColumnCheck integerGrams directData pair1166 971 = true :=
  row_decoded_column integerGrams directData pair1166 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1166 pair0971 20 36 16 35 0 0 0 0 0 pair_query1166.permutations pair_query0971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1166 pair0971 1166 971 102 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0971 holo_map102 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 16 35 36 4 1 14 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 35 16 36 98 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1375 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 35 20 98 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2428 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 16 20 4 1 36 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447 ordered_query1092 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1166_1166 :
    rowColumnCheck integerGrams directData pair1166 1166 = true :=
  row_decoded_column integerGrams directData pair1166 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair1166 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1166
    pair1166 20 36 20 36 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1166.permutations pair_query1166.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1166 pair1166 1166 1166 102 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1166 pair_query1166 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 36 36 0 0 20 36 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36
    20 36 102 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1376 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 36 20 102 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2432
    ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 20 20 0 0 36 20 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2448 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2432 (by decide +kernel) )) scalar056_15)

theorem coefficient_1166_1206 :
    rowColumnCheck integerGrams directData pair1166 1206 = true :=
  row_decoded_column integerGrams directData pair1166 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair1206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1166 pair1206 20 36 21 30 0 0 0 0 0 pair_query1166.permutations pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1166 pair1206 1166 1206 102 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1166 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 21 30 36 64 1 34 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 30 21 36 38 2 21 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 30 20 38 2 27 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2433 ordered_query2030 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 21 20 64 1 16 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2442 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) )) scalar065_10)

theorem coefficient_1166_1255 :
    rowColumnCheck integerGrams directData pair1166 1255 = true :=
  row_decoded_column integerGrams directData pair1166 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair1255 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1166 pair1255 20 36 22 34 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1166.permutations
    pair_query1255.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair1255 1166 1255 102 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query1255 holo_map102 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 34 36 68 1 24 26 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1362 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 34 22 36 34 1 24 26 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1374 ordered_query1510
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 34 20 34 1 36 34 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2434 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 22 20 68 1 36 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2446
    ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1474 (by decide +kernel) )) scalar056_11)

theorem coefficient_1166_1956 :
    rowColumnCheck integerGrams directData pair1166 1956 = true :=
  row_decoded_column integerGrams directData pair1166 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair1956 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair1956 20 36 42 45 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1166.permutations
    pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair1956 1166 1956 102 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 42 45 36 67 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1382 ordered_query3051 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    45 42 36 37 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1385 ordered_query2850 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 42 45 20 37 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2454 ordered_query3035 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 45 42 20 67 3 6 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2457 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1166_2161 :
    rowColumnCheck integerGrams directData pair1166 2161 = true :=
  row_decoded_column integerGrams directData pair1166 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair2161 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair2161 20 36 52 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1166.permutations
    pair_query2161.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair2161 1166 2161 102 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query2161 holo_map102 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 52 55 36 83 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1392 ordered_query3721 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    55 52 36 53 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1395 ordered_query3520 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 52 55 20 53 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2464 ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 55 52 20 83 3 6 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2467 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1166_2266 :
    rowColumnCheck integerGrams directData pair1166 2266 = true :=
  row_decoded_column integerGrams directData pair1166 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair2266 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1166 pair2266 20 36 62 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1166.permutations
    pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData pair1166 pair2266 1166 2266 102 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1166
    pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 62 65 36 82 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1402 ordered_query4391 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 65 62 36 52 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1405 ordered_query4190 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 62 65 20 52 3 4 12 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2474 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 65 62 20 82 3 6 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2477 ordered_query4174
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1167_0302 :
    rowColumnCheck integerGrams directData pair1167 302 = true :=
  row_decoded_column integerGrams directData pair1167 pair0302 302 pair_query0302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair0302 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167
    pair0302 20 37 4 44 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1167.permutations pair_query0302.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1167 pair0302 1167 302 7 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1167 pair_query0302 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 44 37 2 1 14 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1344 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0577 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44
    4 37 5 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1384 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 44 20 5 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2968 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 44 4 20 2 1 7 4 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2523 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0284 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1167_0977 :
    rowColumnCheck integerGrams directData pair1167 977 = true :=
  row_decoded_column integerGrams directData pair1167 pair0977 977 pair_query0977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair0977 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167
    pair0977 20 37 16 41 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1167.permutations pair_query0977.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1167 pair0977 1167 977 7 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1167 pair_query0977 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 41 37 4 1 14 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1356 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0577 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 41 16 37 3 2 5 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1381 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 16 41 20 3 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2495
    ordered_query2767 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 16 20 4 1 7 4 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2520 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0284
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1167_1167 :
    rowColumnCheck integerGrams directData pair1167 1167 = true :=
  row_decoded_column integerGrams directData pair1167 pair1167 1167 pair_query1167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair1167 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1167 pair1167 20 37 20 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1167.permutations
    pair_query1167.permutations (row_hnum_of_cached_queries integerGrams directData pair1167 pair1167 1167 1167 7 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1167
    pair_query1167 holo_map007 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 37 37 0 0 20 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1360 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1377 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 37 20 37 7 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1377 ordered_query1377 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 20 37 20 7 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2499 ordered_query2499 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 20 20 0 0 37 20 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2499 (by decide +kernel) )) scalar036_03)

theorem coefficient_1167_1219 :
    rowColumnCheck integerGrams directData pair1167 1219 = true :=
  row_decoded_column integerGrams directData pair1167 pair1219 1219 pair_query1219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair1219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167 pair1219 20 37 21 43 0 0 0 0 0 pair_query1167.permutations pair_query1219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1167 pair1219 1167 1219 7 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1167 pair_query1219 holo_map007 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21
    43 37 64 1 34 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1377 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 43 21 37 71 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1383 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 43 20 71 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2500 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 21 20 64 1 7 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1427 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0304 (by decide +kernel) )) scalar065_10)

theorem coefficient_1167_1263 :
    rowColumnCheck integerGrams directData pair1167 1263 = true :=
  row_decoded_column integerGrams directData pair1167 pair1263 1263 pair_query1263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair1263 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167 pair1263 20 37 22 42 0 0 0 0 0 pair_query1167.permutations pair_query1263.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1167 pair1263 1167 1263 7 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1167 pair_query1263 holo_map007 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22
    42 37 68 1 24 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0977 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 42 22 37 67 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1382 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 42 20 67 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2501 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 22 20 68 1 7 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1494 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1167_1477 :
    rowColumnCheck integerGrams directData pair1167 1477 = true :=
  row_decoded_column integerGrams directData pair1167 pair1477 1477 pair_query1477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair1477 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167 pair1477 20 37 27 46 0 0 0 0 0 pair_query1167.permutations pair_query1477.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1167 pair1477 1167 1477 7 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1167 pair_query1477 holo_map007 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27
    46 37 32 1 34 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1377 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 46 27 37 39 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1386 ordered_query1846 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 27 46 20 39 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2506 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 27 20 32 1 7 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0304 (by decide +kernel) )) scalar065_10)

theorem coefficient_1167_1728 :
    rowColumnCheck integerGrams directData pair1167 1728 = true :=
  row_decoded_column integerGrams directData pair1167 pair1728 1728 pair_query1728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair1728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167 pair1728 20 37 34 45 0 0 0 0 0 pair_query1167.permutations pair_query1728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1167 pair1728 1167 1728 7 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1167 pair_query1728 holo_map007 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34
    45 37 34 1 24 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0977 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 45 34 37 37 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1385 ordered_query2315 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 34 45 20 37 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2513 ordered_query3035
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 34 20 34 1 7 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2524 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1167_2155 :
    rowColumnCheck integerGrams directData pair1167 2155 = true :=
  row_decoded_column integerGrams directData pair1167 pair2155 2155 pair_query2155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair2155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167 pair2155 20 37 51 64 0 0 0 0 0 pair_query1167.permutations pair_query2155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1167 pair2155 1167 2155 7 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1167 pair_query2155 holo_map007 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51
    64 37 19 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1391 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 64 51 37 20 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1404 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 64 20 20 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2530 ordered_query4308
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 64 51 20 19 2 20 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2543 ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1167_2194 :
    rowColumnCheck integerGrams directData pair1167 2194 = true :=
  row_decoded_column integerGrams directData pair1167 pair2194 2194 pair_query2194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1167 pair2194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1167 pair2194 20 37 54 61 0 0 0 0 0 pair_query1167.permutations pair_query2194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1167 pair2194 1167 2194 7 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1167 pair_query2194 holo_map007 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54
    61 37 21 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1394 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 61 54 37 18 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1401 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 54 61 20 18 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2533 ordered_query4107
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 61 54 20 21 2 20 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2540 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1168_0364 :
    rowColumnCheck integerGrams directData pair1168 364 = true :=
  row_decoded_column integerGrams directData pair1168 pair0364 364 pair_query0364.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1168 pair0364 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1168
    pair0364 20 38 5 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1168.permutations pair_query0364.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1168 pair0364 1168 364 15 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1168 pair_query0364 holo_map015
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 44 38 10 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1345 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 5 38 5 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1384 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 5 44 20 5 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2551 ordered_query2968 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 5 20 10 2 5 2 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2590 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142 (by decide +kernel) )) scalar036_00)

theorem coefficient_1168_1027 :
    rowColumnCheck integerGrams directData pair1168 1027 = true :=
  row_decoded_column integerGrams directData pair1168 pair1027 1027 pair_query1027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1168 pair1027 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1168
    pair1027 20 38 17 41 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1168.permutations pair_query1027.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1168 pair1027 1168 1027 15 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1168 pair_query1027 holo_map015
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 41 38 12 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1357 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 41 17 38 3 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1381 ordered_query1177 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 17 41 20 3 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2563
    ordered_query2767 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 17 20 12 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2587 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1168_1168 :
    rowColumnCheck integerGrams directData pair1168 1168 = true :=
  row_decoded_column integerGrams directData pair1168 pair1168 1168 pair_query1168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1168 pair1168 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1168
    pair1168 20 38 20 38 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1168.permutations pair_query1168.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1168 pair1168 1168 1168 15 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1168 pair_query1168 holo_map015
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 38 38 0 0 20 38 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 38
    20 38 15 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1378 ordered_query1378 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 20 38 20 15 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2566
    ordered_query2566 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 20 20 0 0 38 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2584 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2566 (by decide +kernel) )) scalar036_04)

theorem coefficient_1169_0425 :
    rowColumnCheck integerGrams directData pair1169 425 = true :=
  row_decoded_column integerGrams directData pair1169 pair0425 425 pair_query0425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1169 pair0425 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1169
    pair0425 20 39 6 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1169.permutations pair_query0425.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1169 pair0425 1169 425 143 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1169 pair_query0425 holo_map143
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 44 39 138 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1346 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 6 39 5 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1384 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 6 44 20 5 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2619 ordered_query2968 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 6 20 138 2 5 2 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2657 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142 (by decide +kernel) )) scalar036_00)

theorem coefficient_1169_1076 :
    rowColumnCheck integerGrams directData pair1169 1076 = true :=
  row_decoded_column integerGrams directData pair1169 pair1076 1076 pair_query1076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1169 pair1076 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1169
    pair1076 20 39 18 41 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1169.permutations pair_query1076.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1169 pair1076 1169 1076 143 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1169 pair_query1076 holo_map143
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 41 39 140 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1358 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 41 18 39 3 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1381 ordered_query1245 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 18 41 20 3 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2631
    ordered_query2767 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 18 20 140 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2654 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
