/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch008.coefficient_0370_0489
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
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

theorem coefficient_0370_0489 :
    rowColumnCheck integerGrams directData pair0370 489 = true :=
  row_decoded_column integerGrams directData pair0370 pair0489 489 pair_query0489.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0489 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370
    pair0489 5 50 7 48 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0370.permutations pair_query0489.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0370 pair0489 370 489 157 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0370 pair_query0489
    holo_map157 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 48 50 136 1 21 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0868 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    48 7 50 21 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0383 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 48 5 21 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3357
    ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 7 5 136 1 38 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1551
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0370_0668 :
    rowColumnCheck integerGrams directData pair0370 668 = true :=
  row_decoded_column integerGrams directData pair0370 pair0668 668 pair_query0668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0668 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0370 pair0668 5 50 10 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0370.permutations
    pair_query0668.permutations (row_hnum_of_cached_queries integerGrams directData pair0370 pair0668 370 668 157 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0370
    pair_query0668 holo_map157 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 53 50 192 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    53 10 50 93 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0388 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 53 5 93 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3360
    ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 10 5 192 2 6 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3403 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0370_0885 :
    rowColumnCheck integerGrams directData pair0370 885 = true :=
  row_decoded_column integerGrams directData pair0370 pair0885 885 pair_query0885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0885 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370
    pair0885 5 50 14 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0370.permutations pair_query0885.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0370 pair0885 370 885 157 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0370 pair_query0885 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 52 50 196 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 52 14 50 89 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0387 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 52 5 89 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3364 ordered_query3489
    mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 14 5 196 2 6 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) )) scalar056_06)

theorem coefficient_0370_1894 :
    rowColumnCheck integerGrams directData pair0370 1894 = true :=
  row_decoded_column integerGrams directData pair0370 pair1894 1894 pair_query1894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair1894 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0370 pair1894 5 50 39 61 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0370.permutations
    pair_query1894.permutations (row_hnum_of_cached_queries integerGrams directData pair0370 pair1894 370 1894 157 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0370
    pair_query1894 holo_map157 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 61 50 133 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0374 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    61 39 50 24 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0396 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 61 5 24 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3389 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 61 39 5 133 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3411 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0370_1945 :
    rowColumnCheck integerGrams directData pair0370 1945 = true :=
  row_decoded_column integerGrams directData pair0370 pair1945 1945 pair_query1945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair1945 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370
    pair1945 5 50 41 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0370.permutations pair_query1945.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0370 pair1945 370 1945 157 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0370 pair_query1945
    holo_map157 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 59 50 9 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0376 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 59 41 50 148 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0394 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 41 59 5 148 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3391 ordered_query3958
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 41 5 9 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3409 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0371_0048 :
    rowColumnCheck integerGrams directData pair0371 48 = true :=
  row_decoded_column integerGrams directData pair0371 pair0048 48 pair_query0048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0048 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0371 pair0048 5 51 0 48 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0371.permutations
    pair_query0048.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair0048 371 48 25 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query0048 holo_map025 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 48 51 12 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    48 0 51 21 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0383 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 48 5 21 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3417
    ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 0 5 12 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3465 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0371_0113 :
    rowColumnCheck integerGrams directData pair0371 113 = true :=
  row_decoded_column integerGrams directData pair0371 pair0113 113 pair_query0113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0113 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0371 pair0113 5 51 1 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0371.permutations
    pair_query0113.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair0113 371 113 25 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query0113 holo_map025 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 47 51 4 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0336 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    47 1 51 29 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0382 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 47 5 29 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3418
    ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 1 5 4 1 18 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0371_0181 :
    rowColumnCheck integerGrams directData pair0371 181 = true :=
  row_decoded_column integerGrams directData pair0371 pair0181 181 pair_query0181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0371 pair0181 5 51 2 50 0 0 0 0 0 pair_query0371.permutations pair_query0181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0371 pair0181 371 181 25 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0371 pair_query0181 holo_map025 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 50
    51 132 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 50 2 51 157 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0385 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 50 5 157 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 2 5 132 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0371_0244 :
    rowColumnCheck integerGrams directData pair0371 244 = true :=
  row_decoded_column integerGrams directData pair0371 pair0244 244 pair_query0244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0371 pair0244 5 51 3 49 0 0 0 0 0 pair_query0371.permutations pair_query0244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0371 pair0244 371 244 25 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0371 pair_query0244 holo_map025 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 49
    51 140 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 49 3 51 149 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0384 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 49 5 149 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 3 5 140 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_0371_0371 :
    rowColumnCheck integerGrams directData pair0371 371 = true :=
  row_decoded_column integerGrams directData pair0371 pair0371 371 pair_query0371.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0371 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0371
    pair0371 5 51 5 51 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0371.permutations pair_query0371.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0371 pair0371 371 371 25 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0371 pair_query0371 holo_map025 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 51 51 0 0 5 51 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 5 51 25 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0386 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 51 5 25 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3422 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 5 5 0 0 51 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3468 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3422 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0371_0610 :
    rowColumnCheck integerGrams directData pair0371 610 = true :=
  row_decoded_column integerGrams directData pair0371 pair0610 610 pair_query0610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0610 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0371 pair0610 5 51 9 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0371.permutations
    pair_query0610.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair0610 371 610 25 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query0610 holo_map025 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 52 51 64 1 31 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0344 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 52 9 51 89 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0387 ordered_query0654 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 52 5 89 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3426 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 52 9 5 64 1 38 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3469 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541 (by decide +kernel) )) scalar063_00)

theorem coefficient_0371_0833 :
    rowColumnCheck integerGrams directData pair0371 833 = true :=
  row_decoded_column integerGrams directData pair0371 pair0833 833 pair_query0833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair0833 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0371 pair0833 5 51 13 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0371.permutations
    pair_query0833.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair0833 371 833 25 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query0833 holo_map025 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 53 51 68 1 21 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0348 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0878 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 53 13 51 93 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0388 ordered_query0922 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 53 5 93 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3430 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 53 13 5 68 1 28 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3470 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1151 (by decide +kernel) )) scalar063_00)

theorem coefficient_0371_1040 :
    rowColumnCheck integerGrams directData pair0371 1040 = true :=
  row_decoded_column integerGrams directData pair0371 pair1040 1040 pair_query1040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1040 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0371 pair1040 5 51 17 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0371.permutations
    pair_query1040.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair1040 371 1040 25 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query1040 holo_map025 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 54 51 6 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0352 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    54 17 51 31 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0389 ordered_query1190 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 17 54 5 31 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3434
    ordered_query3623 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 17 5 6 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3471 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0371_1363 :
    rowColumnCheck integerGrams directData pair0371 1363 = true :=
  row_decoded_column integerGrams directData pair0371 pair1363 1363 pair_query1363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1363 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0371 pair1363 5 51 24 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0371.permutations
    pair_query1363.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair1363 371 1363 25 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query1363 holo_map025 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 55 51 38 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0359 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    55 24 51 63 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0390 ordered_query1659 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 24 55 5 63 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3441
    ordered_query3690 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 24 5 38 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3472 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0371_1637 :
    rowColumnCheck integerGrams directData pair0371 1637 = true :=
  row_decoded_column integerGrams directData pair0371 pair1637 1637 pair_query1637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1637 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0371 pair1637 5 51 31 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0371.permutations
    pair_query1637.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair1637 371 1637 25 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query1637 holo_map025 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 56 51 36 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0366 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 56 31 51 61 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0391 ordered_query2128 mixed_map061 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 31 56 5 61 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3448 ordered_query3757 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    56 31 5 36 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3473 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0371_1834 :
    rowColumnCheck integerGrams directData pair0371 1834 = true :=
  row_decoded_column integerGrams directData pair0371 pair1834 1834 pair_query1834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1834 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0371 pair1834 5 51 37 58 0 0 0 0 0 pair_query0371.permutations pair_query1834.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0371 pair1834 371 1834 25 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0371 pair_query1834 holo_map025 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 58 51 13 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 58 37 51 20 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0393 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 58 5 20 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query3891
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 37 5 13 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3475 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0371_1862 :
    rowColumnCheck integerGrams directData pair0371 1862 = true :=
  row_decoded_column integerGrams directData pair0371 pair1862 1862 pair_query1862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1862 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0371 pair1862 5 51 38 57 0 0 0 0 0 pair_query0371.permutations pair_query1862.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0371 pair1862 371 1862 25 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0371 pair_query1862 holo_map025 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    38 57 51 5 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 57 38 51 28 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 57 5 28 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3455 ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 38 5 5 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0371_1893 :
    rowColumnCheck integerGrams directData pair0371 1893 = true :=
  row_decoded_column integerGrams directData pair0371 pair1893 1893 pair_query1893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1893 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0371
    pair1893 5 51 39 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0371.permutations pair_query1893.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0371 pair1893 371 1893 25 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0371 pair_query1893 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 60 51 133 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0374 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 60 39 51 156 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0395 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 60 5 156 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3456 ordered_query4025
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60 39 5 133 3 15 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3477 ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0371_1919 :
    rowColumnCheck integerGrams directData pair0371 1919 = true :=
  row_decoded_column integerGrams directData pair0371 pair1919 1919 pair_query1919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0371 pair1919 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0371 pair1919 5 51 40 59 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0371.permutations
    pair_query1919.permutations (row_hnum_of_cached_queries integerGrams directData pair0371 pair1919 371 1919 25 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0371
    pair_query1919 holo_map025 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 59 51 141 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0375 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    59 40 51 148 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0394 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 59 5 148 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3457 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    59 40 5 141 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3476 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0372_0119 :
    rowColumnCheck integerGrams directData pair0372 119 = true :=
  row_decoded_column integerGrams directData pair0372 pair0119 119 pair_query0119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372 pair0119 5 52 1 53 0 0 0 0 0 pair_query0372.permutations pair_query0119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0372 pair0119 372 119 89 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0372 pair_query0119 holo_map089 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    53 52 4 1 11 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0478 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 53 1 52 93 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0388 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 1 53 5 93 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 1 5 4 1 28 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0372_0372 :
    rowColumnCheck integerGrams directData pair0372 372 = true :=
  row_decoded_column integerGrams directData pair0372 pair0372 372 pair_query0372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0372 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372
    pair0372 5 52 5 52 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0372.permutations pair_query0372.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0372 pair0372 372 372 89 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0372 pair_query0372 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 52 52 0 0 5 52 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 52 5
    52 89 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0387 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 52 5 89 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3489
    ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 5 5 0 0 52 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3489 (by decide +kernel) )) scalar056_13)

theorem coefficient_0372_0609 :
    rowColumnCheck integerGrams directData pair0372 609 = true :=
  row_decoded_column integerGrams directData pair0372 pair0609 609 pair_query0609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0609 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372
    pair0609 5 52 9 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0372.permutations pair_query0609.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0372 pair0609 372 609 89 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0372 pair_query0609
    holo_map089 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 51 52 64 1 31 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0344 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    51 9 52 25 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0386 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 51 5 25 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3493
    ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 9 5 64 1 28 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1141
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0372_0774 :
    rowColumnCheck integerGrams directData pair0372 774 = true :=
  row_decoded_column integerGrams directData pair0372 pair0774 774 pair_query0774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0774 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372 pair0774 5 52 12 48 0 0 0 0 0 pair_query0372.permutations pair_query0774.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0372 pair0774 372 774 89 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0372 pair_query0774 holo_map089 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12
    48 52 76 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 48 12 52 21 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 48 5 21 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 12 5 76 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0372_0827 :
    rowColumnCheck integerGrams directData pair0372 827 = true :=
  row_decoded_column integerGrams directData pair0372 pair0827 827 pair_query0827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372 pair0827 5 52 13 47 0 0 0 0 0 pair_query0372.permutations pair_query0827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0372 pair0827 372 827 89 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0372 pair_query0827 holo_map089 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13
    47 52 68 1 21 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0848 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 47 13 52 29 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 47 5 29 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3497 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 13 5 68 1 18 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0751 (by decide +kernel) )) scalar065_10)

theorem coefficient_0372_0883 :
    rowColumnCheck integerGrams directData pair0372 883 = true :=
  row_decoded_column integerGrams directData pair0372 pair0883 883 pair_query0883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0883 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372
    pair0883 5 52 14 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0372.permutations pair_query0883.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0372 pair0883 372 883 89 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0372 pair_query0883 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 50 52 196 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 14 52 157 3 3 6 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0385 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 50 5 157 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3498 ordered_query3355
    mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 14 5 196 2 15 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) )) scalar056_06)

theorem coefficient_0372_0934 :
    rowColumnCheck integerGrams directData pair0372 934 = true :=
  row_decoded_column integerGrams directData pair0372 pair0934 934 pair_query0934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair0934 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0372 pair0934 5 52 15 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0372.permutations
    pair_query0934.permutations (row_hnum_of_cached_queries integerGrams directData pair0372 pair0934 372 934 89 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0372
    pair_query0934 holo_map089 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 49 52 204 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    49 15 52 149 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0384 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 49 5 149 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3499
    ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 15 5 204 2 15 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3533 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0372_1868 :
    rowColumnCheck integerGrams directData pair0372 1868 = true :=
  row_decoded_column integerGrams directData pair0372 pair1868 1868 pair_query1868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair1868 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0372 pair1868 5 52 38 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0372.permutations
    pair_query1868.permutations (row_hnum_of_cached_queries integerGrams directData pair0372 pair1868 372 1868 89 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0372
    pair_query1868 holo_map089 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 63 52 5 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0373 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    63 38 52 92 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0398 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 63 5 92 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3522 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    63 38 5 5 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3547 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0627 (by decide +kernel) )) scalar056_02)

theorem coefficient_0372_1993 :
    rowColumnCheck integerGrams directData pair0372 1993 = true :=
  row_decoded_column integerGrams directData pair0372 pair1993 1993 pair_query1993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0372 pair1993 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0372
    pair1993 5 52 43 58 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0372.permutations pair_query1993.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0372 pair1993 372 1993 89 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0372 pair_query1993
    holo_map089 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 43 58 52 77 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0378 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    58 43 52 20 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0393 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 58 5 20 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3527 ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 58 43 5 77 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3542 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_0373_0118 :
    rowColumnCheck integerGrams directData pair0373 118 = true :=
  row_decoded_column integerGrams directData pair0373 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373 pair0118 5 53 1 52 0 0 0 0 0 pair_query0373.permutations pair_query0118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0373 pair0118 373 118 93 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0373 pair_query0118 holo_map093 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    52 53 4 1 11 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0468 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 52 1 53 89 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0387 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 1 52 5 89 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 1 5 4 1 38 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1521 (by decide +kernel) )) scalar065_10)

theorem coefficient_0373_0373 :
    rowColumnCheck integerGrams directData pair0373 373 = true :=
  row_decoded_column integerGrams directData pair0373 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0373 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373
    pair0373 5 53 5 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0373.permutations pair_query0373.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0373 pair0373 373 373 93 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0373 pair_query0373 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 53 53 0 0 5 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 53 5
    53 93 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0388 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 53 5 93 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3556
    ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 5 5 0 0 53 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3556 (by decide +kernel) )) scalar056_13)

theorem coefficient_0373_0548 :
    rowColumnCheck integerGrams directData pair0373 548 = true :=
  row_decoded_column integerGrams directData pair0373 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0548 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373 pair0548 5 53 8 48 0 0 0 0 0 pair_query0373.permutations pair_query0548.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0373 pair0548 373 548 93 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0373 pair_query0548 holo_map093 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8
    48 53 72 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 48 8 53 21 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 48 5 21 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 8 5 72 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0373_0605 :
    rowColumnCheck integerGrams directData pair0373 605 = true :=
  row_decoded_column integerGrams directData pair0373 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0605 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373 pair0605 5 53 9 47 0 0 0 0 0 pair_query0373.permutations pair_query0605.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0373 pair0605 373 605 93 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0373 pair_query0605 holo_map093 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9
    47 53 64 1 31 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 47 9 53 29 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 47 5 29 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3560 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 9 5 64 1 18 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0741 (by decide +kernel) )) scalar065_10)

theorem coefficient_0373_0665 :
    rowColumnCheck integerGrams directData pair0373 665 = true :=
  row_decoded_column integerGrams directData pair0373 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0665 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0373 pair0665 5 53 10 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0373.permutations
    pair_query0665.permutations (row_hnum_of_cached_queries integerGrams directData pair0373 pair0665 373 665 93 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0373
    pair_query0665 holo_map093 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 50 53 192 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    50 10 53 157 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0385 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 50 5 157 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3561
    ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 10 5 192 2 15 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3601 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0373_0720 :
    rowColumnCheck integerGrams directData pair0373 720 = true :=
  row_decoded_column integerGrams directData pair0373 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0720 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373
    pair0720 5 53 11 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0373.permutations pair_query0720.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0373 pair0720 373 720 93 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0373 pair_query0720 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 49 53 200 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 11 53 149 3 4 5 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0384 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 49 5 149 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3562 ordered_query3288
    mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 11 5 200 2 15 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) )) scalar056_06)

theorem coefficient_0373_0831 :
    rowColumnCheck integerGrams directData pair0373 831 = true :=
  row_decoded_column integerGrams directData pair0373 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair0831 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373
    pair0831 5 53 13 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0373.permutations pair_query0831.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0373 pair0831 373 831 93 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0373 pair_query0831
    holo_map093 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 51 53 68 1 21 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0348 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0868 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    51 13 53 25 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0386 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 51 5 25 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3564
    ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 13 5 68 1 38 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1551
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0373_1867 :
    rowColumnCheck integerGrams directData pair0373 1867 = true :=
  row_decoded_column integerGrams directData pair0373 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair1867 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0373
    pair1867 5 53 38 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0373.permutations pair_query1867.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0373 pair1867 373 1867 93 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0373 pair_query1867
    holo_map093 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 62 53 5 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0373 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 62 38 53 88 3 6 16 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0397 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 62 5 88 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3589 ordered_query4159
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 38 5 5 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3613 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0373_1969 :
    rowColumnCheck integerGrams directData pair0373 1969 = true :=
  row_decoded_column integerGrams directData pair0373 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0373 pair1969 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0373 pair1969 5 53 42 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0373.permutations
    pair_query1969.permutations (row_hnum_of_cached_queries integerGrams directData pair0373 pair1969 373 1969 93 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0373
    pair_query1969 holo_map093 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 42 58 53 73 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0377 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    58 42 53 20 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0393 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 58 5 20 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3593 ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 58 42 5 73 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3609 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0374_0374 :
    rowColumnCheck integerGrams directData pair0374 374 = true :=
  row_decoded_column integerGrams directData pair0374 pair0374 374 pair_query0374.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0374 pair0374 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0374
    pair0374 5 54 5 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0374.permutations pair_query0374.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0374 pair0374 374 374 31 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0374 pair_query0374 holo_map031 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 54 54 0 0 5 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 54 5 54 31 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0389 ordered_query0389 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 5 54 5 31 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3623 ordered_query3623 mixed_map031
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 5 5 0 0 54 5 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3623 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0374_1037 :
    rowColumnCheck integerGrams directData pair0374 1037 = true :=
  row_decoded_column integerGrams directData pair0374 pair1037 1037 pair_query1037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0374 pair1037 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0374
    pair1037 5 54 17 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0374.permutations pair_query1037.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0374 pair1037 374 1037 31 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0374 pair_query1037 holo_map031
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 51 54 6 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0352 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 17 54 25 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0386 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 51 5 25 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3635 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 17 5 6 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0374_1178 :
    rowColumnCheck integerGrams directData pair0374 1178 = true :=
  row_decoded_column integerGrams directData pair0374 pair1178 1178 pair_query1178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0374 pair1178 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0374
    pair1178 5 54 20 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0374.permutations pair_query1178.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0374 pair1178 374 1178 31 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0374 pair_query1178 holo_map031
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 48 54 10 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0355 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 20 54 21 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0383 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 48 5 21 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3638 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 20 5 10 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3666 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0375_0375 :
    rowColumnCheck integerGrams directData pair0375 375 = true :=
  row_decoded_column integerGrams directData pair0375 pair0375 375 pair_query0375.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0375 pair0375 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0375
    pair0375 5 55 5 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0375.permutations pair_query0375.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0375 pair0375 375 375 63 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0375 pair_query0375 holo_map063 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 55 55 0 0 5 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 55 5 55 63 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0390 ordered_query0390 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 5 55 5 63 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3690 ordered_query3690 mixed_map063
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 5 5 0 0 55 5 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3690 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0375_1359 :
    rowColumnCheck integerGrams directData pair0375 1359 = true :=
  row_decoded_column integerGrams directData pair0375 pair1359 1359 pair_query1359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0375 pair1359 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0375
    pair1359 5 55 24 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0375.permutations pair_query1359.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0375 pair1359 375 1359 63 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0375 pair_query1359 holo_map063
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 51 55 38 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0359 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 24 55 25 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0386 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 51 5 25 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3709 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 24 5 38 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3736 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0375_1479 :
    rowColumnCheck integerGrams directData pair0375 1479 = true :=
  row_decoded_column integerGrams directData pair0375 pair1479 1479 pair_query1479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0375 pair1479 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0375
    pair1479 5 55 27 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0375.permutations pair_query1479.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0375 pair1479 375 1479 63 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0375 pair_query1479 holo_map063
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 48 55 42 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0362 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 27 55 21 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0383 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 48 5 21 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3712 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 27 5 42 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3733 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0376_0376 :
    rowColumnCheck integerGrams directData pair0376 376 = true :=
  row_decoded_column integerGrams directData pair0376 pair0376 376 pair_query0376.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0376 pair0376 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0376
    pair0376 5 56 5 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0376.permutations pair_query0376.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0376 pair0376 376 376 61 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0376 pair_query0376 holo_map061 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 56 56 0 0 5 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 56 5 56 61 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0391 ordered_query0391 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 5 56 5 61 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3757 ordered_query3757 mixed_map061
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 5 5 0 0 56 5 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3757 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0376_1632 :
    rowColumnCheck integerGrams directData pair0376 1632 = true :=
  row_decoded_column integerGrams directData pair0376 pair1632 1632 pair_query1632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0376 pair1632 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0376
    pair1632 5 56 31 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0376.permutations pair_query1632.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0376 pair1632 376 1632 61 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0376 pair_query1632 holo_map061
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 51 56 36 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0366 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51
    31 56 25 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0386 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 51 5 25 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3783
    ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 31 5 36 2 15 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3803 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0376_1731 :
    rowColumnCheck integerGrams directData pair0376 1731 = true :=
  row_decoded_column integerGrams directData pair0376 pair1731 1731 pair_query1731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0376 pair1731 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0376
    pair1731 5 56 34 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0376.permutations pair_query1731.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0376 pair1731 376 1731 61 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0376 pair_query1731 holo_map061
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 48 56 40 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0369 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48
    34 56 21 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0383 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 48 5 21 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3786
    ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 48 34 5 40 2 15 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3800 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0377_0127 :
    rowColumnCheck integerGrams directData pair0377 127 = true :=
  row_decoded_column integerGrams directData pair0377 pair0127 127 pair_query0127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0127 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377
    pair0127 5 57 1 61 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0377.permutations pair_query0127.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0377 pair0127 377 127 28 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0377 pair_query0127 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 61 57 4 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0336 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 1 57 24 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0396 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 61 5 24 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3820
    ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 1 5 4 1 9 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0361 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0377_0316 :
    rowColumnCheck integerGrams directData pair0377 316 = true :=
  row_decoded_column integerGrams directData pair0377 pair0316 316 pair_query0316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0316 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377
    pair0316 5 57 4 58 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0377.permutations pair_query0316.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0377 pair0316 377 316 28 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0377 pair_query0316 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 58 57 8 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0339 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 4 57 20 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0393 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 58 5 20 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3823
    ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 4 5 8 1 9 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0361 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0377_0377 :
    rowColumnCheck integerGrams directData pair0377 377 = true :=
  row_decoded_column integerGrams directData pair0377 pair0377 377 pair_query0377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0377 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0377 pair0377 5 57 5 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0377.permutations
    pair_query0377.permutations (row_hnum_of_cached_queries integerGrams directData pair0377 pair0377 377 377 28 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0377
    pair_query0377 holo_map028 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 57 57 0 0 5 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0392 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 57 5 57 28 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0392 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 57 5 28 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3824 ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 5 5 0 0 57 5 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3824 (by decide +kernel) )) scalar036_03)

theorem coefficient_0377_0441 :
    rowColumnCheck integerGrams directData pair0377 441 = true :=
  row_decoded_column integerGrams directData pair0377 pair0441 441 pair_query0441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0441 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377 pair0441 5 57 6 60 0 0 0 0 0 pair_query0377.permutations pair_query0441.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0377 pair0441 377 441 28 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0377 pair_query0441 holo_map028 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 60
    57 128 1 31 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 60 6 57 156 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0395 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 60 5 156 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3825 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 6 5 128 1 9 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_0377_0500 :
    rowColumnCheck integerGrams directData pair0377 500 = true :=
  row_decoded_column integerGrams directData pair0377 pair0500 500 pair_query0500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377 pair0500 5 57 7 59 0 0 0 0 0 pair_query0377.permutations pair_query0500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0377 pair0500 377 500 28 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0377 pair_query0500 holo_map028 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 59
    57 136 1 21 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0859 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 59 7 57 148 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0394 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 59 5 148 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3826 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 7 5 136 1 9 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0391 (by decide +kernel) )) scalar065_10)

theorem coefficient_0377_0621 :
    rowColumnCheck integerGrams directData pair0377 621 = true :=
  row_decoded_column integerGrams directData pair0377 pair0621 621 pair_query0621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0621 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377 pair0621 5 57 9 63 0 0 0 0 0 pair_query0377.permutations pair_query0621.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0377 pair0621 377 621 28 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0377 pair_query0621 holo_map028 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 63
    57 64 1 31 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 63 9 57 92 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0398 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 9 63 5 92 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3828 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 9 5 64 1 9 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_0377_0842 :
    rowColumnCheck integerGrams directData pair0377 842 = true :=
  row_decoded_column integerGrams directData pair0377 pair0842 842 pair_query0842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair0842 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377 pair0842 5 57 13 62 0 0 0 0 0 pair_query0377.permutations pair_query0842.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0377 pair0842 377 842 28 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0377 pair_query0842 holo_map028 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 62
    57 68 1 21 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0859 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 62 13 57 88 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0397 ordered_query0928 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 13 62 5 88 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3832 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 13 5 68 1 9 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0391 (by decide +kernel) )) scalar065_10)

theorem coefficient_0377_1856 :
    rowColumnCheck integerGrams directData pair0377 1856 = true :=
  row_decoded_column integerGrams directData pair0377 pair1856 1856 pair_query1856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair1856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377 pair1856 5 57 38 51 0 0 0 0 0 pair_query0377.permutations pair_query1856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0377 pair1856 377 1856 28 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0377 pair_query1856 holo_map028 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38
    51 57 5 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 51 38 57 25 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 51 5 25 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3857 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 38 5 5 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3870 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0377_1934 :
    rowColumnCheck integerGrams directData pair0377 1934 = true :=
  row_decoded_column integerGrams directData pair0377 pair1934 1934 pair_query1934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0377 pair1934 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0377 pair1934 5 57 41 48 0 0 0 0 0 pair_query0377.permutations pair_query1934.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0377 pair1934 377 1934 28 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0377 pair_query1934 holo_map028 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41
    48 57 9 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 48 41 57 21 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 48 5 21 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 41 5 9 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3867 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0378_0061 :
    rowColumnCheck integerGrams directData pair0378 61 = true :=
  row_decoded_column integerGrams directData pair0378 pair0061 61 pair_query0061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0061 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0378 pair0061 5 58 0 61 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0378.permutations
    pair_query0061.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair0061 378 61 20 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query0061 holo_map020 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 61 58 12 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    61 0 58 24 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0396 ordered_query0058 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 61 5 24 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 61 0 5 12 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3947 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0378_0315 :
    rowColumnCheck integerGrams directData pair0378 315 = true :=
  row_decoded_column integerGrams directData pair0378 pair0315 315 pair_query0315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0315 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0378 pair0315 5 58 4 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0378.permutations
    pair_query0315.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair0315 378 315 20 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query0315 holo_map020 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 57 58 8 1 11 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0339 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    57 4 58 28 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0392 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 57 5 28 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3890
    ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 4 5 8 1 19 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0761
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0378_0378 :
    rowColumnCheck integerGrams directData pair0378 378 = true :=
  row_decoded_column integerGrams directData pair0378 pair0378 378 pair_query0378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0378 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0378
    pair0378 5 58 5 58 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0378.permutations pair_query0378.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0378 pair0378 378 378 20 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0378 pair_query0378 holo_map020 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 58 58 0 0 5 58 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0393 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 5 58 20 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0393 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 58 5 20 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3891
    ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 5 5 0 0 58 5 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3944 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3891 (by decide +kernel) )) scalar063_06)

theorem coefficient_0378_0440 :
    rowColumnCheck integerGrams directData pair0378 440 = true :=
  row_decoded_column integerGrams directData pair0378 pair0440 440 pair_query0440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0440 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0378 pair0440 5 58 6 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0378.permutations
    pair_query0440.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair0440 378 440 20 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query0440 holo_map020 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 59 58 128 1 31 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0341 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 59 6 58 148 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0394 ordered_query0460 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 59 5 148 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3892 ordered_query3958 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 59 6 5 128 1 39 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3945 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581 (by decide +kernel) )) scalar063_00)

theorem coefficient_0378_0501 :
    rowColumnCheck integerGrams directData pair0378 501 = true :=
  row_decoded_column integerGrams directData pair0378 pair0501 501 pair_query0501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0501 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0378 pair0501 5 58 7 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0378.permutations
    pair_query0501.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair0501 378 501 20 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query0501 holo_map020 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 60 58 136 1 21 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0342 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0879 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 60 7 58 156 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0395 ordered_query0527 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 60 5 156 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3893 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 60 7 5 136 1 29 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3946 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1191 (by decide +kernel) )) scalar063_00)

theorem coefficient_0378_0563 :
    rowColumnCheck integerGrams directData pair0378 563 = true :=
  row_decoded_column integerGrams directData pair0378 pair0563 563 pair_query0563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0563 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0378 pair0563 5 58 8 63 0 0 0 0 0 pair_query0378.permutations pair_query0563.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0378 pair0563 378 563 20 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0378 pair_query0563 holo_map020 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 63
    58 72 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 63 8 58 92 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0398 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8 63 5 92 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3894 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 8 5 72 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3949 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0378_0788 :
    rowColumnCheck integerGrams directData pair0378 788 = true :=
  row_decoded_column integerGrams directData pair0378 pair0788 788 pair_query0788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair0788 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0378 pair0788 5 58 12 62 0 0 0 0 0 pair_query0378.permutations pair_query0788.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0378 pair0788 378 788 20 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0378 pair_query0788 holo_map020 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 62
    58 76 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 62 12 58 88 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0397 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 12 62 5 88 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3898 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 12 5 76 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3948 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0378_1194 :
    rowColumnCheck integerGrams directData pair0378 1194 = true :=
  row_decoded_column integerGrams directData pair0378 pair1194 1194 pair_query1194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair1194 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0378 pair1194 5 58 20 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0378.permutations
    pair_query1194.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair1194 378 1194 20 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query1194 holo_map020 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 64 58 10 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0355 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    64 20 58 30 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0399 ordered_query1398 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 20 64 5 30 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3906
    ordered_query4293 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 20 5 10 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3950 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0378_1496 :
    rowColumnCheck integerGrams directData pair0378 1496 = true :=
  row_decoded_column integerGrams directData pair0378 pair1496 1496 pair_query1496.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair1496 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0378 pair1496 5 58 27 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0378.permutations
    pair_query1496.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair1496 378 1496 20 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query1496 holo_map020 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 65 58 42 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0362 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    65 27 58 62 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0400 ordered_query1867 mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 27 65 5 62 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3913
    ordered_query4360 mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 27 5 42 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3951 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0378_1749 :
    rowColumnCheck integerGrams directData pair0378 1749 = true :=
  row_decoded_column integerGrams directData pair0378 pair1749 1749 pair_query1749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair1749 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0378 pair1749 5 58 34 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0378.permutations
    pair_query1749.permutations (row_hnum_of_cached_queries integerGrams directData pair0378 pair1749 378 1749 20 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0378
    pair_query1749 holo_map020 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 66 58 40 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0369 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 66 34 58 60 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0401 ordered_query2336 First066Data.first066_mixed_map060
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 34 66 5 60 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3920 ordered_query4427 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 66 34 5 40 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3952 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0378_1827 :
    rowColumnCheck integerGrams directData pair0378 1827 = true :=
  row_decoded_column integerGrams directData pair0378 pair1827 1827 pair_query1827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair1827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0378 pair1827 5 58 37 51 0 0 0 0 0 pair_query0378.permutations pair_query1827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0378 pair1827 378 1827 20 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0378 pair_query1827 holo_map020 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 51 58 13 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 51 37 58 25 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 51 5 25 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3923 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 51 37 5 13 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3937 ordered_query2484 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0378_1933 :
    rowColumnCheck integerGrams directData pair0378 1933 = true :=
  row_decoded_column integerGrams directData pair0378 pair1933 1933 pair_query1933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0378 pair1933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0378 pair1933 5 58 41 47 0 0 0 0 0 pair_query0378.permutations pair_query1933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0378 pair1933 378 1933 20 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0378 pair_query1933 holo_map020 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    41 47 58 9 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 47 41 58 29 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 47 5 29 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3927 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 41 5 9 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3933 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
