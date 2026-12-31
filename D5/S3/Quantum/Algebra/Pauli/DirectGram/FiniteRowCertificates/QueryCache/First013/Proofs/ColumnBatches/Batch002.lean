/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch002.coefficient_0801_0336
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0801_0336 :
    rowColumnCheck integerGrams directData pair0801 336 = true :=
  row_decoded_column integerGrams directData pair0801 pair0336 336 pair_query0336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0336 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801 pair0336 13 21 5 16 0 0 0 0 0 pair_query0801.permutations pair_query0336.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0801 pair0336 801 336 14 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0801 pair_query0336 holo_map014 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 16
    21 68 1 31 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 16 5 21 74 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query0356 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 5 16 13 74 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1412 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 5 13 68 1 14 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0581 (by decide +kernel) )) scalar065_10)

theorem coefficient_0801_0400 :
    rowColumnCheck integerGrams directData pair0801 400 = true :=
  row_decoded_column integerGrams directData pair0801 pair0400 400 pair_query0400.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0400 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0801 pair0400 13 21 6 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0801.permutations
    pair_query0400.permutations (row_hnum_of_cached_queries integerGrams directData pair0801 pair0400 801 400 14 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0801
    pair_query0400 holo_map014 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 19 21 196 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    19 6 21 202 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0890 ordered_query0423 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 6 19 13 202 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1413 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    19 6 13 196 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1426 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0330 (by decide +kernel) )) scalar056_02)

theorem coefficient_0801_0459 :
    rowColumnCheck integerGrams directData pair0801 459 = true :=
  row_decoded_column integerGrams directData pair0801 pair0459 459 pair_query0459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0459 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801
    pair0459 13 21 7 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0801.permutations pair_query0459.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0801 pair0459 801 459 14 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0801 pair_query0459 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 18 21 204 2 26 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0878 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 7 21 194 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0889 ordered_query0490 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 18 13 194 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1414 ordered_query1219
    mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 7 13 204 2 11 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) )) scalar056_06)

theorem coefficient_0801_0580 :
    rowColumnCheck integerGrams directData pair0801 580 = true :=
  row_decoded_column integerGrams directData pair0801 pair0580 580 pair_query0580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0580 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801
    pair0580 13 21 9 22 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0801.permutations pair_query0580.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0801 pair0580 801 580 14 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0801 pair_query0580 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 22 21 4 1 31 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0880 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 9 21 10 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0893 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 22 13 10 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1416 ordered_query1487 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 9 13 4 1 24 21 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0981 (by decide +kernel) )) scalar036_01)

theorem coefficient_0801_0801 :
    rowColumnCheck integerGrams directData pair0801 801 = true :=
  row_decoded_column integerGrams directData pair0801 pair0801 801 pair_query0801.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair0801 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801
    pair0801 13 21 13 21 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0801.permutations pair_query0801.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0801 pair0801 801 801 14 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0801 pair_query0801 holo_map014 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 21 21 0 0 13 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0892 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 13 21 14 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0892 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 21 13 14 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1420 ordered_query1420
    mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 13 13 0 0 21 13 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1428 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1420 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0801_1342 :
    rowColumnCheck integerGrams directData pair0801 1342 = true :=
  row_decoded_column integerGrams directData pair0801 pair1342 1342 pair_query1342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair1342 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0801 pair1342 13 21 24 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0801.permutations
    pair_query1342.permutations (row_hnum_of_cached_queries integerGrams directData pair0801 pair1342 801 1342 14 3 6 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0801
    pair_query1342 holo_map014 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 34 21 98 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0895 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    34 24 21 108 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0905 ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24 34 13 108 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1431 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 24 13 98 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1441 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0627 (by decide +kernel) )) scalar056_02)

theorem coefficient_0801_1462 :
    rowColumnCheck integerGrams directData pair0801 1462 = true :=
  row_decoded_column integerGrams directData pair0801 pair1462 1462 pair_query1462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0801 pair1462 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0801
    pair1462 13 21 27 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0801.permutations pair_query1462.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0801 pair1462 801 1462 14 3 6 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0801 pair_query1462 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 31 21 110 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0898 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 27 21 96 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 31 13 96 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1434
    ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 31 27 13 110 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1438 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0802_0017 :
    rowColumnCheck integerGrams directData pair0802 17 = true :=
  row_decoded_column integerGrams directData pair0802 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0017 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0802 pair0017 13 22 0 17 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0802.permutations
    pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair0017 802 17 10 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 17 22 72 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 0 22 66 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0888 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 17 13 66 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1474
    ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 0 13 72 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1491 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0802_0082 :
    rowColumnCheck integerGrams directData pair0802 82 = true :=
  row_decoded_column integerGrams directData pair0802 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0082 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0802 pair0082 13 22 1 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0802.permutations
    pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair0082 802 82 10 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 16 22 64 1 11 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0872 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 1 22 74 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0887 ordered_query0089 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 1 16 13 74 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1475
    ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 1 13 64 1 14 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0561
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0802_0150 :
    rowColumnCheck integerGrams directData pair0802 150 = true :=
  row_decoded_column integerGrams directData pair0802 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0802 pair0150 13 22 2 19 0 0 0 0 0 pair_query0802.permutations pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0802 pair0150 802 150 10 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0802 pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 19
    22 192 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 19 2 22 202 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0890 ordered_query0156 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 2 19 13 202 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 2 13 192 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0802_0213 :
    rowColumnCheck integerGrams directData pair0802 213 = true :=
  row_decoded_column integerGrams directData pair0802 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0802 pair0213 13 22 3 18 0 0 0 0 0 pair_query0802.permutations pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0802 pair0213 802 213 10 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0802 pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 18
    22 200 2 18 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 18 3 22 194 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0889 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 3 18 13 194 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 3 13 200 2 11 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0802_0340 :
    rowColumnCheck integerGrams directData pair0802 340 = true :=
  row_decoded_column integerGrams directData pair0802 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0340 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0802 pair0340 13 22 5 20 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0802.permutations
    pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair0340 802 340 10 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 20 22 68 1 31 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0876 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 20 5 22 78 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0891 ordered_query0357 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 20 13 78 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1479 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 20 5 13 68 1 34 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1494 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1381 (by decide +kernel) )) scalar063_00)

theorem coefficient_0802_0579 :
    rowColumnCheck integerGrams directData pair0802 579 = true :=
  row_decoded_column integerGrams directData pair0802 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0579 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0802 pair0579 13 22 9 21 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0802.permutations
    pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair0579 802 579 10 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 21 22 4 1 31 24 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0880 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    21 9 22 14 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0892 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 21 13 14 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1483
    ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 9 13 4 1 34 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1495 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1381
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0802_0802 :
    rowColumnCheck integerGrams directData pair0802 802 = true :=
  row_decoded_column integerGrams directData pair0802 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair0802 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0802
    pair0802 13 22 13 22 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0802.permutations pair_query0802.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0802 pair0802 802 802 10 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0802 pair_query0802 holo_map010 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 22 22 0 0 13 22 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0893 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 13 22 10 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0893 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 22 13 10 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1487 ordered_query1487
    mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 13 13 0 0 22 13 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1496 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1487 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0802_1296 :
    rowColumnCheck integerGrams directData pair0802 1296 = true :=
  row_decoded_column integerGrams directData pair0802 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair1296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0802 pair1296 13 22 23 31 0 0 0 0 0 pair_query0802.permutations pair_query1296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0802 pair1296 802 1296 10 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0802 pair_query1296 holo_map010 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 23
    31 22 106 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 31 23 22 96 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23 31 13 96 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query2090
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 31 23 13 106 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1505 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0802_1338 :
    rowColumnCheck integerGrams directData pair0802 1338 = true :=
  row_decoded_column integerGrams directData pair0802 pair1338 1338 pair_query1338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair1338 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0802 pair1338 13 22 24 30 0 0 0 0 0 pair_query0802.permutations pair_query1338.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0802 pair1338 802 1338 10 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0802 pair_query1338 holo_map010 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24
    30 22 98 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 30 24 22 104 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 24 30 13 104 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1498 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30 24 13 98 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1621
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0802_1383 :
    rowColumnCheck integerGrams directData pair0802 1383 = true :=
  row_decoded_column integerGrams directData pair0802 pair1383 1383 pair_query1383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair1383 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0802 pair1383 13 22 25 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0802.permutations
    pair_query1383.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair1383 802 1383 10 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query1383 holo_map010 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 33 22 226 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0896 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 33 25 22 232 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0904 ordered_query1697 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25 33 13 232 3 17 10 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1499 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 33 25 13 226 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1507 ordered_query1688 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0802_1423 :
    rowColumnCheck integerGrams directData pair0802 1423 = true :=
  row_decoded_column integerGrams directData pair0802 pair1423 1423 pair_query1423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair1423 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0802
    pair1423 13 22 26 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0802.permutations pair_query1423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0802 pair1423 802 1423 10 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0802 pair_query1423 holo_map010 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 32 22 234 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0897 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32 26 22 224 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0903 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26 32 13 224 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1500 ordered_query2157
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 32 26 13 234 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1506 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0802_1849 :
    rowColumnCheck integerGrams directData pair0802 1849 = true :=
  row_decoded_column integerGrams directData pair0802 pair1849 1849 pair_query1849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair1849 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0802 pair1849 13 22 38 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0802.permutations
    pair_query1849.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair1849 802 1849 10 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query1849 holo_map010 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 44 22 65 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0909 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    44 38 22 75 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0915 ordered_query2568 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 38 44 13 75 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1512
    ordered_query2961 mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 38 13 65 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1518 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0802_2094 :
    rowColumnCheck integerGrams directData pair0802 2094 = true :=
  row_decoded_column integerGrams directData pair0802 pair2094 2094 pair_query2094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair2094 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0802 pair2094 13 22 48 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0802.permutations
    pair_query2094.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair2094 802 2094 10 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query2094 holo_map010 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 54 22 81 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0919 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    54 48 22 91 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0925 ordered_query3238 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 48 54 13 91 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1522
    ordered_query3631 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 48 13 81 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1528 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0802_2239 :
    rowColumnCheck integerGrams directData pair0802 2239 = true :=
  row_decoded_column integerGrams directData pair0802 pair2239 2239 pair_query2239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0802 pair2239 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0802 pair2239 13 22 58 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0802.permutations
    pair_query2239.permutations (row_hnum_of_cached_queries integerGrams directData pair0802 pair2239 802 2239 10 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0802
    pair_query2239 holo_map010 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 64 22 80 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0929 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 64 58 22 90 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0935 ordered_query3908 mixed_map090 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 58 64 13 90 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1532 ordered_query4301 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    64 58 13 80 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1538 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0803_0095 :
    rowColumnCheck integerGrams directData pair0803 95 = true :=
  row_decoded_column integerGrams directData pair0803 pair0095 95 pair_query0095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0095 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803
    pair0095 13 23 1 29 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0803.permutations pair_query0095.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0803 pair0095 803 95 106 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0803 pair_query0095 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 29 23 64 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0872 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 1 23 42 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0900 ordered_query0090 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 1 29 13 42 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1542 ordered_query1956 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 1 13 64 1 5 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0201 (by decide +kernel) )) scalar036_02)

theorem coefficient_0803_0348 :
    rowColumnCheck integerGrams directData pair0803 348 = true :=
  row_decoded_column integerGrams directData pair0803 pair0348 348 pair_query0348.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0348 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803 pair0348 13 23 5 28 0 0 0 0 0 pair_query0803.permutations pair_query0348.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0803 pair0348 803 348 106 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0803 pair_query0348 holo_map106 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5
    28 23 68 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 28 5 23 46 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0899 ordered_query0358 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 5 28 13 46 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1546 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 5 13 68 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0803_0585 :
    rowColumnCheck integerGrams directData pair0803 585 = true :=
  row_decoded_column integerGrams directData pair0803 pair0585 585 pair_query0585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0585 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803 pair0585 13 23 9 27 0 0 0 0 0 pair_query0803.permutations pair_query0585.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0803 pair0585 803 585 106 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0803 pair_query0585 holo_map106 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    27 23 4 1 31 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 27 9 23 110 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0898 ordered_query0626 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0110
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 9 27 13 110 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1550 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 9 13 4 1 5 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0803_0750 :
    rowColumnCheck integerGrams directData pair0803 750 = true :=
  row_decoded_column integerGrams directData pair0803 pair0750 750 pair_query0750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0750 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803
    pair0750 13 23 12 24 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0803.permutations pair_query0750.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0803 pair0750 803 750 106 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0803 pair_query0750 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 24 23 8 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0883 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 12 23 98 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0895 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 12 24 13 98 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1553 ordered_query1621 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 12 13 8 1 5 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0203 (by decide +kernel) )) scalar036_02)

theorem coefficient_0803_0803 :
    rowColumnCheck integerGrams directData pair0803 803 = true :=
  row_decoded_column integerGrams directData pair0803 pair0803 803 pair_query0803.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0803 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0803 pair0803 13 23 13 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0803.permutations
    pair_query0803.permutations (row_hnum_of_cached_queries integerGrams directData pair0803 pair0803 803 803 106 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0803
    pair_query0803 holo_map106 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 23 23 0 0 13 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0884 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0894 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 23 13 23 106 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0894 ordered_query0894 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 13 23 13 106 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1554 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 13 13 0 0 23 13 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1554 (by decide +kernel) )) scalar036_03)

theorem coefficient_0803_0859 :
    rowColumnCheck integerGrams directData pair0803 859 = true :=
  row_decoded_column integerGrams directData pair0803 pair0859 859 pair_query0859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0859 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803 pair0859 13 23 14 26 0 0 0 0 0 pair_query0803.permutations pair_query0859.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0803 pair0859 803 859 106 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0803 pair_query0859 holo_map106 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14
    26 23 128 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 26 14 23 234 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0897 ordered_query0961 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 14 26 13 234 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1555 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 14 13 128 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )) scalar065_10)

theorem coefficient_0803_0910 :
    rowColumnCheck integerGrams directData pair0803 910 = true :=
  row_decoded_column integerGrams directData pair0803 pair0910 910 pair_query0910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair0910 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803 pair0910 13 23 15 25 0 0 0 0 0 pair_query0803.permutations pair_query0910.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0803 pair0910 803 910 106 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0803 pair_query0910 holo_map106 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15
    25 23 136 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 25 15 23 226 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0896 ordered_query1028 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 15 25 13 226 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1556 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 15 13 136 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1566 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )) scalar065_10)

theorem coefficient_0803_1022 :
    rowColumnCheck integerGrams directData pair0803 1022 = true :=
  row_decoded_column integerGrams directData pair0803 pair1022 1022 pair_query1022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair1022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803 pair1022 13 23 17 36 0 0 0 0 0 pair_query0803.permutations pair_query1022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0803 pair1022 803 1022 106 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0803 pair_query1022 holo_map106 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 36 23 66 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 17 23 40 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query1162 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 17 36 13 40 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1558 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 36 17 13 66 2 20 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1577 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0803_1252 :
    rowColumnCheck integerGrams directData pair0803 1252 = true :=
  row_decoded_column integerGrams directData pair0803 pair1252 1252 pair_query1252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0803 pair1252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0803 pair1252 13 23 22 31 0 0 0 0 0 pair_query0803.permutations pair_query1252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0803 pair1252 803 1252 106 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0803 pair_query1252 holo_map106 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    22 31 23 10 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query2100 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 31 22 23 96 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 31 13 96 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1563 ordered_query2090
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 31 22 13 10 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1572 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0804_0029 :
    rowColumnCheck integerGrams directData pair0804 29 = true :=
  row_decoded_column integerGrams directData pair0804 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0029 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0804 pair0029 13 24 0 29 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0804.permutations
    pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair0029 804 29 98 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 29 24 72 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    29 0 24 42 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0900 ordered_query0024 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 0 29 13 42 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1608
    ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 0 13 72 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1637 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0804_0286 :
    rowColumnCheck integerGrams directData pair0804 286 = true :=
  row_decoded_column integerGrams directData pair0804 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0286 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0804 pair0286 13 24 4 28 0 0 0 0 0 pair_query0804.permutations pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0804 pair0286 804 286 98 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0804 pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4
    28 24 76 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 28 4 24 46 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0899 ordered_query0292 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 4 28 13 46 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1612 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 4 13 76 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0804_0527 :
    rowColumnCheck integerGrams directData pair0804 527 = true :=
  row_decoded_column integerGrams directData pair0804 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0527 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0804 pair0527 13 24 8 27 0 0 0 0 0 pair_query0804.permutations pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0804 pair0527 804 527 98 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0804 pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    27 24 12 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 27 8 24 110 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0898 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 27 13 110 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1616 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 8 13 12 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0804_0749 :
    rowColumnCheck integerGrams directData pair0804 749 = true :=
  row_decoded_column integerGrams directData pair0804 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0749 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0804 pair0749 13 24 12 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0804.permutations
    pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair0749 804 749 98 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 23 24 8 1 13 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0883 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    23 12 24 106 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0894 ordered_query0828 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 12 23 13 106 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1620
    ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 12 13 8 1 15 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0603
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0804_0804 :
    rowColumnCheck integerGrams directData pair0804 804 = true :=
  row_decoded_column integerGrams directData pair0804 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0804 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0804
    pair0804 13 24 13 24 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0804.permutations pair_query0804.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0804 pair0804 804 804 98 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0804 pair_query0804 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 24 24 0 0 13 24 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0895 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 13 24 98 2 2 2 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0895 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 24 13 98 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1621 ordered_query1621
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 13 13 0 0 24 13 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1621 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0804_0858 :
    rowColumnCheck integerGrams directData pair0804 858 = true :=
  row_decoded_column integerGrams directData pair0804 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0858 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0804 pair0858 13 24 14 25 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0804.permutations
    pair_query0858.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair0858 804 858 98 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query0858 holo_map098 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 25 24 128 1 33 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0885 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 25 14 24 226 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0896 ordered_query0962 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 14 25 13 226 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1622 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 25 14 13 128 1 35 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1633 ordered_query0951 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423 (by decide +kernel) )) scalar063_00)

theorem coefficient_0804_0911 :
    rowColumnCheck integerGrams directData pair0804 911 = true :=
  row_decoded_column integerGrams directData pair0804 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0911 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0804 pair0911 13 24 15 26 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0804.permutations
    pair_query0911.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair0911 804 911 98 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query0911 holo_map098 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 26 24 136 1 23 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0886 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 26 15 24 234 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0897 ordered_query1029 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 15 26 13 234 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1623 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 26 15 13 136 1 25 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1634 ordered_query1018 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_0804_0972 :
    rowColumnCheck integerGrams directData pair0804 972 = true :=
  row_decoded_column integerGrams directData pair0804 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair0972 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0804 pair0972 13 24 16 36 0 0 0 0 0 pair_query0804.permutations pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0804 pair0972 804 972 98 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0804 pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 36 24 74 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 16 24 40 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query1096 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 16 36 13 40 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1624 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 36 16 13 74 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1644 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0804_1165 :
    rowColumnCheck integerGrams directData pair0804 1165 = true :=
  row_decoded_column integerGrams directData pair0804 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair1165 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0804
    pair1165 13 24 20 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0804.permutations pair_query1165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0804 pair1165 804 1165 98 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0804 pair_query1165 holo_map098 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 35 24 78 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0891 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 35 20 24 44 3 6 17 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0906 ordered_query1364 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 35 13 44 3 14 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1628 ordered_query2358
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 35 20 13 78 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1643 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0804_1210 :
    rowColumnCheck integerGrams directData pair0804 1210 = true :=
  row_decoded_column integerGrams directData pair0804 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair1210 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0804 pair1210 13 24 21 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0804.permutations
    pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair1210 804 1210 98 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 34 24 14 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0892 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    34 21 24 108 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0905 ordered_query1431 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 34 13 108 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1629 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    34 21 13 14 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1642 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0804_1251 :
    rowColumnCheck integerGrams directData pair0804 1251 = true :=
  row_decoded_column integerGrams directData pair0804 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair1251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0804 pair1251 13 24 22 30 0 0 0 0 0 pair_query0804.permutations pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0804 pair1251 804 1251 98 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0804 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    22 30 24 10 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 30 22 24 104 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query1498 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 22 30 13 104 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1630 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 30 22 13 10 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1638 ordered_query1487 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0804_1980 :
    rowColumnCheck integerGrams directData pair0804 1980 = true :=
  row_decoded_column integerGrams directData pair0804 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair1980 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0804 pair1980 13 24 43 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0804.permutations
    pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair1980 804 1980 98 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 45 24 9 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0914 ordered_query3039 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    45 43 24 107 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0916 ordered_query2905 mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 43 45 13 107 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1651
    ordered_query3028 mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 45 43 13 9 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1653 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0804_2175 :
    rowColumnCheck integerGrams directData pair0804 2175 = true :=
  row_decoded_column integerGrams directData pair0804 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair2175 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0804 pair2175 13 24 53 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0804.permutations
    pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair2175 804 2175 98 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 55 24 25 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0924 ordered_query3709 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    55 53 24 123 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0926 ordered_query3575 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 53 55 13 123 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1661
    ordered_query3698 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 55 53 13 25 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1663 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0804_2270 :
    rowColumnCheck integerGrams directData pair0804 2270 = true :=
  row_decoded_column integerGrams directData pair0804 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0804 pair2270 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0804 pair2270 13 24 63 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0804.permutations
    pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData pair0804 pair2270 804 2270 98 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0804
    pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 65 24 24 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0934 ordered_query4379 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 65 63 24 122 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0936 ordered_query4245 mixed_map122 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 63 65 13 122 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1671 ordered_query4368 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    65 63 13 24 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1673 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0805_0224 :
    rowColumnCheck integerGrams directData pair0805 224 = true :=
  row_decoded_column integerGrams directData pair0805 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0224 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805 pair0224 13 25 3 29 0 0 0 0 0 pair_query0805.permutations pair_query0224.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0805 pair0224 805 224 226 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0805 pair_query0224 holo_map226 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3
    29 25 200 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 29 3 25 42 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query0226 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 3 29 13 42 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1678 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 3 13 200 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0805_0469 :
    rowColumnCheck integerGrams directData pair0805 469 = true :=
  row_decoded_column integerGrams directData pair0805 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0469 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805
    pair0469 13 25 7 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0805.permutations pair_query0469.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0805 pair0469 805 469 226 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0805 pair_query0469
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 28 25 204 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0878 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    28 7 25 46 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0899 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 28 13 46 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1682
    ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 7 13 204 2 3 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0805_0698 :
    rowColumnCheck integerGrams directData pair0805 698 = true :=
  row_decoded_column integerGrams directData pair0805 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0698 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0805 pair0698 13 25 11 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0805.permutations
    pair_query0698.permutations (row_hnum_of_cached_queries integerGrams directData pair0805 pair0698 805 698 226 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0805
    pair_query0698 holo_map226 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 27 25 140 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    27 11 25 110 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0898 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 27 13 110 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1686
    ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 11 13 140 2 3 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1702 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0805_0752 :
    rowColumnCheck integerGrams directData pair0805 752 = true :=
  row_decoded_column integerGrams directData pair0805 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805 pair0752 13 25 12 26 0 0 0 0 0 pair_query0805.permutations pair_query0752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0805 pair0752 805 752 226 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0805 pair_query0752 holo_map226 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 26 25 8 1 13 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 26 12 25 234 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0897 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 26 13 234 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1687 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 12 13 8 1 25 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_0805_0805 :
    rowColumnCheck integerGrams directData pair0805 805 = true :=
  row_decoded_column integerGrams directData pair0805 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0805 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805
    pair0805 13 25 13 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0805.permutations pair_query0805.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0805 pair0805 805 805 226 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0805 pair_query0805 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 25 25 0 0 13 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0896 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25
    13 25 226 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0896 ordered_query0896 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 25 13 226 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1688
    ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 13 13 0 0 25 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1688 (by decide +kernel) )) scalar056_13)

theorem coefficient_0805_0857 :
    rowColumnCheck integerGrams directData pair0805 857 = true :=
  row_decoded_column integerGrams directData pair0805 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0857 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805
    pair0857 13 25 14 24 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0805.permutations pair_query0857.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0805 pair0857 805 857 226 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0805 pair_query0857
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 24 25 128 1 33 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0885 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    24 14 25 98 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0895 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 24 13 98 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1689
    ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 14 13 128 1 25 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0805_0908 :
    rowColumnCheck integerGrams directData pair0805 908 = true :=
  row_decoded_column integerGrams directData pair0805 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair0908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805 pair0908 13 25 15 23 0 0 0 0 0 pair_query0805.permutations pair_query0908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0805 pair0908 805 908 226 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0805 pair_query0908 holo_map226 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 23 25 136 1 23 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 23 15 25 106 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1030 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 15 23 13 106 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1690 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 15 13 136 1 15 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1698 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )) scalar065_10)

theorem coefficient_0805_1119 :
    rowColumnCheck integerGrams directData pair0805 1119 = true :=
  row_decoded_column integerGrams directData pair0805 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair1119 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0805
    pair1119 13 25 19 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0805.permutations pair_query1119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0805 pair1119 805 1119 226 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0805 pair_query1119
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 36 25 202 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0890 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    36 19 25 40 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0907 ordered_query1298 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 19 36 13 40 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1694 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 36 19 13 202 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1711 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_0805_1254 :
    rowColumnCheck integerGrams directData pair0805 1254 = true :=
  row_decoded_column integerGrams directData pair0805 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0805 pair1254 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0805 pair1254 13 25 22 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0805.permutations
    pair_query1254.permutations (row_hnum_of_cached_queries integerGrams directData pair0805 pair1254 805 1254 226 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0805
    pair_query1254 holo_map226 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 33 25 10 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0893 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    33 22 25 232 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0904 ordered_query1499 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 33 13 232 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1697 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    33 22 13 10 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1708 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0806_0160 :
    rowColumnCheck integerGrams directData pair0806 160 = true :=
  row_decoded_column integerGrams directData pair0806 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806 pair0160 13 26 2 29 0 0 0 0 0 pair_query0806.permutations pair_query0160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0806 pair0160 806 160 234 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0806 pair_query0160 holo_map234 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2
    29 26 192 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 29 2 26 42 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query0160 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 2 29 13 42 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1744 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 2 13 192 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0806_0409 :
    rowColumnCheck integerGrams directData pair0806 409 = true :=
  row_decoded_column integerGrams directData pair0806 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0409 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0806 pair0409 13 26 6 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0806.permutations
    pair_query0409.permutations (row_hnum_of_cached_queries integerGrams directData pair0806 pair0409 806 409 234 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0806
    pair_query0409 holo_map234 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 28 26 196 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    28 6 26 46 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0899 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 28 13 46 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1748
    ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 6 13 196 2 3 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1770 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0806_0642 :
    rowColumnCheck integerGrams directData pair0806 642 = true :=
  row_decoded_column integerGrams directData pair0806 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0642 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806
    pair0642 13 26 10 27 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0806.permutations pair_query0642.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0806 pair0642 806 642 234 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0806 pair_query0642
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 27 26 132 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    27 10 26 110 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0898 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 27 13 110 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1752
    ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 10 13 132 2 3 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0806_0751 :
    rowColumnCheck integerGrams directData pair0806 751 = true :=
  row_decoded_column integerGrams directData pair0806 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806 pair0751 13 26 12 25 0 0 0 0 0 pair_query0806.permutations pair_query0751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0806 pair0751 806 751 234 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0806 pair_query0751 holo_map234 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 25 26 8 1 13 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 25 12 26 226 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0896 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 12 25 13 226 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1754 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 12 13 8 1 35 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1767 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1403 (by decide +kernel) )) scalar065_10)

theorem coefficient_0806_0806 :
    rowColumnCheck integerGrams directData pair0806 806 = true :=
  row_decoded_column integerGrams directData pair0806 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0806 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806
    pair0806 13 26 13 26 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0806.permutations pair_query0806.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0806 pair0806 806 806 234 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0806 pair_query0806 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 26 26 0 0 13 26 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0897 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26
    13 26 234 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0897 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 26 13 234 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1755
    ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 13 13 0 0 26 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1755 (by decide +kernel) )) scalar056_13)

theorem coefficient_0806_0856 :
    rowColumnCheck integerGrams directData pair0806 856 = true :=
  row_decoded_column integerGrams directData pair0806 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806 pair0856 13 26 14 23 0 0 0 0 0 pair_query0806.permutations pair_query0856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0806 pair0856 806 856 234 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0806 pair_query0856 holo_map234 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    14 23 26 128 1 33 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 23 14 26 106 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query0964 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 14 23 13 106 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1756 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 14 13 128 1 15 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )) scalar065_10)

theorem coefficient_0806_0909 :
    rowColumnCheck integerGrams directData pair0806 909 = true :=
  row_decoded_column integerGrams directData pair0806 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair0909 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806
    pair0909 13 26 15 24 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0806.permutations pair_query0909.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0806 pair0909 806 909 234 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0806 pair_query0909
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 24 26 136 1 23 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0886 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    24 15 26 98 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0895 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 24 13 98 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1757
    ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 15 13 136 1 35 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1766 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1433
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0806_1071 :
    rowColumnCheck integerGrams directData pair0806 1071 = true :=
  row_decoded_column integerGrams directData pair0806 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair1071 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0806 pair1071 13 26 18 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0806.permutations
    pair_query1071.permutations (row_hnum_of_cached_queries integerGrams directData pair0806 pair1071 806 1071 234 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0806
    pair_query1071 holo_map234 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 36 26 194 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0889 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    36 18 26 40 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0907 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 36 13 40 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1760 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 36 18 13 194 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1778 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0806_1253 :
    rowColumnCheck integerGrams directData pair0806 1253 = true :=
  row_decoded_column integerGrams directData pair0806 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0806 pair1253 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0806
    pair1253 13 26 22 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0806.permutations pair_query1253.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0806 pair1253 806 1253 234 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0806 pair_query1253
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 32 26 10 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0893 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32 22 26 224 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0903 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 32 13 224 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1764 ordered_query2157
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 22 13 10 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1774 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0807_0094 :
    rowColumnCheck integerGrams directData pair0807 94 = true :=
  row_decoded_column integerGrams directData pair0807 pair0094 94 pair_query0094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807 pair0094 13 27 1 28 0 0 0 0 0 pair_query0807.permutations pair_query0094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0807 pair0094 807 94 110 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0807 pair_query0094 holo_map110 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1
    28 27 64 1 11 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0465 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 28 1 27 46 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0899 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 28 13 46 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 1 13 64 1 35 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0807_0349 :
    rowColumnCheck integerGrams directData pair0807 349 = true :=
  row_decoded_column integerGrams directData pair0807 pair0349 349 pair_query0349.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0349 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807
    pair0349 13 27 5 29 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0807.permutations pair_query0349.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0807 pair0349 807 349 110 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0807 pair_query0349
    holo_map110 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 29 27 68 1 31 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0876 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    29 5 27 42 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0900 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 29 13 42 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1814
    ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 5 13 68 1 25 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0807_0524 :
    rowColumnCheck integerGrams directData pair0807 524 = true :=
  row_decoded_column integerGrams directData pair0807 pair0524 524 pair_query0524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0524 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807 pair0524 13 27 8 24 0 0 0 0 0 pair_query0807.permutations pair_query0524.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0807 pair0524 807 524 110 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0807 pair_query0524 holo_map110 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    24 27 12 2 25 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 24 8 27 98 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 24 13 98 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1817 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 8 13 12 2 12 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0807_0581 :
    rowColumnCheck integerGrams directData pair0807 581 = true :=
  row_decoded_column integerGrams directData pair0807 pair0581 581 pair_query0581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807 pair0581 13 27 9 23 0 0 0 0 0 pair_query0807.permutations pair_query0581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0807 pair0581 807 581 110 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0807 pair_query0581 holo_map110 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    23 27 4 1 31 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 23 9 27 106 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query0630 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 23 13 106 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1818 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 9 13 4 1 15 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )) scalar065_10)

theorem coefficient_0807_0641 :
    rowColumnCheck integerGrams directData pair0807 641 = true :=
  row_decoded_column integerGrams directData pair0807 pair0641 641 pair_query0641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0641 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807
    pair0641 13 27 10 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0807.permutations pair_query0641.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0807 pair0641 807 641 110 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0807 pair_query0641 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 26 27 132 2 27 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0881 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 10 27 234 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0897 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 26 13 234 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1819 ordered_query1755
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 10 13 132 2 12 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0807_0696 :
    rowColumnCheck integerGrams directData pair0807 696 = true :=
  row_decoded_column integerGrams directData pair0807 pair0696 696 pair_query0696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0696 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0807 pair0696 13 27 11 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0807.permutations
    pair_query0696.permutations (row_hnum_of_cached_queries integerGrams directData pair0807 pair0696 807 696 110 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0807
    pair_query0696 holo_map110 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 25 27 140 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    25 11 27 226 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0896 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 25 13 226 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1820 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    25 11 13 140 2 12 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1834 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0359 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
