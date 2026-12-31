/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch009.coefficient_0441_0500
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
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

theorem coefficient_0441_0500 :
    rowColumnCheck integerGrams directData pair0441 500 = true :=
  row_decoded_column integerGrams directData pair0441 pair0500 500 pair_query0500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0500 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441
    pair0500 6 60 7 59 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0441.permutations pair_query0500.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0441 pair0500 441 500 28 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0500 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 59 60 8 1 21 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0409 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0869 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 7 60 20 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0461 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 59 6 20 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4027
    ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 7 6 8 1 39 31 40 1
    1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1591
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0441_0621 :
    rowColumnCheck integerGrams directData pair0441 621 = true :=
  row_decoded_column integerGrams directData pair0441 pair0621 621 pair_query0621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0621 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441
    pair0621 6 60 9 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0441.permutations pair_query0621.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0441 pair0621 441 621 28 3 3 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0621 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 63 60 192 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 63 9 60 220 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0465 ordered_query0663 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 9 63 6 220 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4029 ordered_query4227
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 9 6 192 2 7 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4083 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_06)

theorem coefficient_0441_0842 :
    rowColumnCheck integerGrams directData pair0441 842 = true :=
  row_decoded_column integerGrams directData pair0441 pair0842 842 pair_query0842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0842 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0441 pair0842 6 60 13 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0441.permutations
    pair_query0842.permutations (row_hnum_of_cached_queries integerGrams directData pair0441 pair0842 441 842 28 3 3 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0441
    pair_query0842 holo_map028 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 62 60 196 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    62 13 60 216 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0464 ordered_query0931 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 62 6 216 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4033 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    62 13 6 196 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4082 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0223 (by decide +kernel) )) scalar056_02)

theorem coefficient_0441_1856 :
    rowColumnCheck integerGrams directData pair0441 1856 = true :=
  row_decoded_column integerGrams directData pair0441 pair1856 1856 pair_query1856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair1856 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0441 pair1856 6 60 38 51 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0441.permutations
    pair_query1856.permutations (row_hnum_of_cached_queries integerGrams directData pair0441 pair1856 441 1856 28 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0441
    pair_query1856 holo_map028 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 51 60 133 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0440 ordered_query3477 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    51 38 60 153 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0453 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 51 6 153 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4058
    ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 51 38 6 133 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4071 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0441_1934 :
    rowColumnCheck integerGrams directData pair0441 1934 = true :=
  row_decoded_column integerGrams directData pair0441 pair1934 1934 pair_query1934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair1934 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0441
    pair1934 6 60 41 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0441.permutations pair_query1934.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0441 pair1934 441 1934 28 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0441 pair_query1934 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 48 60 137 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0443 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 41 60 149 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0450 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 48 6 149 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4061 ordered_query3222
    mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 41 6 137 2 27 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4068 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) )) scalar056_06)

theorem coefficient_0442_0059 :
    rowColumnCheck integerGrams directData pair0442 59 = true :=
  row_decoded_column integerGrams directData pair0442 pair0059 59 pair_query0059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0059 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0442 pair0059 6 61 0 59 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0442.permutations
    pair_query0059.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair0059 442 59 152 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query0059 holo_map152 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 59 61 140 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    59 0 61 20 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0461 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 59 6 20 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4087 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 59 0 6 140 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4146 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_0442_0126 :
    rowColumnCheck integerGrams directData pair0442 126 = true :=
  row_decoded_column integerGrams directData pair0442 pair0126 126 pair_query0126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0126 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0442 pair0126 6 61 1 60 0 0 0 0 0 pair_query0442.permutations pair_query0126.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0442 pair0126 442 126 152 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0126 holo_map152 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    60 61 132 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 60 1 61 28 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0462 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 60 6 28 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4088 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 1 6 132 2 16 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4147 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_0442_0188 :
    rowColumnCheck integerGrams directData pair0442 188 = true :=
  row_decoded_column integerGrams directData pair0442 pair0188 188 pair_query0188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0188 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0442 pair0188 6 61 2 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0442.permutations
    pair_query0188.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair0188 442 188 152 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query0188 holo_map152 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 57 61 4 1 12 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0404 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    57 2 61 156 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0459 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 57 6 156 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4089
    ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 2 6 4 1 19 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4144 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0762
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0442_0253 :
    rowColumnCheck integerGrams directData pair0442 253 = true :=
  row_decoded_column integerGrams directData pair0442 pair0253 253 pair_query0253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0442 pair0253 6 61 3 58 0 0 0 0 0 pair_query0442.permutations pair_query0253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0442 pair0253 442 253 152 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0253 holo_map152 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    58 61 12 2 18 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 58 3 61 148 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0460 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0054
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 58 6 148 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4090 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 3 6 12 2 16 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4145 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_0442_0442 :
    rowColumnCheck integerGrams directData pair0442 442 = true :=
  row_decoded_column integerGrams directData pair0442 pair0442 442 pair_query0442.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0442 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0442
    pair0442 6 61 6 61 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0442.permutations pair_query0442.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0442 pair0442 442 442 152 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0442 holo_map152
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 61 61 0 0 6 61 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 6
    61 152 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0463 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 61 6 152 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4093 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 6 6 0 0 61 6 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4148 ordered_query0408 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4093 (by decide +kernel) )) scalar063_06)

theorem coefficient_0442_0677 :
    rowColumnCheck integerGrams directData pair0442 677 = true :=
  row_decoded_column integerGrams directData pair0442 pair0677 677 pair_query0677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0677 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0442 pair0677 6 61 10 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0442.permutations
    pair_query0677.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair0677 442 677 152 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query0677 holo_map152 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 62 61 64 1 32 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0412 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1309 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 62 10 61 216 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0464 ordered_query0731 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 10 62 6 216 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4097 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 62 10 6 64 1 39 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4149 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1582 (by decide +kernel) )) scalar063_00)

theorem coefficient_0442_0896 :
    rowColumnCheck integerGrams directData pair0442 896 = true :=
  row_decoded_column integerGrams directData pair0442 pair0896 896 pair_query0896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0896 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0442 pair0896 6 61 14 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0442.permutations
    pair_query0896.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair0896 442 896 152 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query0896 holo_map152 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 63 61 68 1 22 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0416 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0919 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 14 61 220 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0465 ordered_query0999 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 14 63 6 220 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4101 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 63 14 6 68 1 29 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4150 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1192 (by decide +kernel) )) scalar063_00)

theorem coefficient_0442_1099 :
    rowColumnCheck integerGrams directData pair0442 1099 = true :=
  row_decoded_column integerGrams directData pair0442 pair1099 1099 pair_query1099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1099 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0442 pair1099 6 61 18 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0442.permutations
    pair_query1099.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair1099 442 1099 152 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query1099 holo_map152 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 64 61 6 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0420 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    64 18 61 158 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0466 ordered_query1267 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 18 64 6 158 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4105
    ordered_query4294 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 18 6 6 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4151 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0442_1415 :
    rowColumnCheck integerGrams directData pair0442 1415 = true :=
  row_decoded_column integerGrams directData pair0442 pair1415 1415 pair_query1415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1415 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0442 pair1415 6 61 25 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0442.permutations
    pair_query1415.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair1415 442 1415 152 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query1415 holo_map152 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 65 61 38 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0427 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    65 25 61 190 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0467 ordered_query1736 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 25 65 6 190 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4112
    ordered_query4361 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 25 6 38 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4152 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0442_1682 :
    rowColumnCheck integerGrams directData pair0442 1682 = true :=
  row_decoded_column integerGrams directData pair0442 pair1682 1682 pair_query1682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1682 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0442 pair1682 6 61 32 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0442.permutations
    pair_query1682.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair1682 442 1682 152 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query1682 holo_map152 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 66 61 36 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0434 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 66 32 61 188 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0468 ordered_query2205 First066Data.first066_mixed_map188
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 32 66 6 188 4 4 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4119 ordered_query4428 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 66 32 6 36 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4153 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0442_1825 :
    rowColumnCheck integerGrams directData pair0442 1825 = true :=
  row_decoded_column integerGrams directData pair0442 pair1825 1825 pair_query1825.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1825 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0442 pair1825 6 61 37 49 0 0 0 0 0 pair_query0442.permutations pair_query1825.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0442 pair1825 442 1825 152 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1825 holo_map152 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 49 61 141 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 49 37 61 21 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 49 6 21 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4124 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 37 6 141 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4136 ordered_query2485 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0442_1855 :
    rowColumnCheck integerGrams directData pair0442 1855 = true :=
  row_decoded_column integerGrams directData pair0442 pair1855 1855 pair_query1855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1855 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0442
    pair1855 6 61 38 50 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0442.permutations pair_query1855.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0442 pair1855 442 1855 152 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1855 holo_map152
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 50 61 133 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0440 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 38 61 29 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0452 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 50 6 29 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4125 ordered_query3356
    mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 38 6 133 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4137 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0442_1880 :
    rowColumnCheck integerGrams directData pair0442 1880 = true :=
  row_decoded_column integerGrams directData pair0442 pair1880 1880 pair_query1880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0442 pair1880 6 61 39 47 0 0 0 0 0 pair_query0442.permutations pair_query1880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0442 pair1880 442 1880 152 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1880 holo_map152 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 47 61 5 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0441 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 47 39 61 157 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 47 6 157 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4126 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 39 6 5 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4134 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0442_1908 :
    rowColumnCheck integerGrams directData pair0442 1908 = true :=
  row_decoded_column integerGrams directData pair0442 pair1908 1908 pair_query1908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1908 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0442 pair1908 6 61 40 48 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0442.permutations
    pair_query1908.permutations (row_hnum_of_cached_queries integerGrams directData pair0442 pair1908 442 1908 152 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0442
    pair_query1908 holo_map152 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 48 61 13 3 3 14 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0442 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    48 40 61 149 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0450 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 48 6 149 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4127 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    48 40 6 13 3 17 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4135 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0316 (by decide +kernel) )) scalar063_02)

theorem coefficient_0443_0194 :
    rowColumnCheck integerGrams directData pair0443 194 = true :=
  row_decoded_column integerGrams directData pair0443 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443 pair0194 6 62 2 63 0 0 0 0 0 pair_query0443.permutations pair_query0194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0443 pair0194 443 194 216 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0194 holo_map216 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    63 62 4 1 12 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0519 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 63 2 62 220 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0465 ordered_query0196 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 2 63 6 220 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4156 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 2 6 4 1 29 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1162 (by decide +kernel) )) scalar065_10)

theorem coefficient_0443_0443 :
    rowColumnCheck integerGrams directData pair0443 443 = true :=
  row_decoded_column integerGrams directData pair0443 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0443 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443
    pair0443 6 62 6 62 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0443.permutations pair_query0443.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0443 pair0443 443 443 216 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0443 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 62 62 0 0 6 62 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 62 6
    62 216 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0464 ordered_query0464 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 62 6 216 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4160
    ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 6 6 0 0 62 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4216 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4160 (by decide +kernel) )) scalar056_13)

theorem coefficient_0443_0676 :
    rowColumnCheck integerGrams directData pair0443 676 = true :=
  row_decoded_column integerGrams directData pair0443 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0676 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443
    pair0676 6 62 10 61 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0443.permutations pair_query0676.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0443 pair0676 443 676 216 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0676
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 61 62 64 1 32 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0412 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    61 10 62 152 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0463 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 61 6 152 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4164 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 61 10 6 64 1 29 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4215 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1182 (by decide +kernel) )) scalar036_01)

theorem coefficient_0443_0785 :
    rowColumnCheck integerGrams directData pair0443 785 = true :=
  row_decoded_column integerGrams directData pair0443 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0785 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443 pair0785 6 62 12 59 0 0 0 0 0 pair_query0443.permutations pair_query0785.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0443 pair0785 443 785 216 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0785 holo_map216 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12
    59 62 204 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 59 12 62 20 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 59 6 20 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 12 6 204 2 16 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4213 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0443_0840 :
    rowColumnCheck integerGrams directData pair0443 840 = true :=
  row_decoded_column integerGrams directData pair0443 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0840 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0443 pair0840 6 62 13 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0443.permutations
    pair_query0840.permutations (row_hnum_of_cached_queries integerGrams directData pair0443 pair0840 443 840 216 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0443
    pair_query0840 holo_map216 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 60 62 196 2 22 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    60 13 62 28 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0462 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 60 6 28 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4167
    ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 13 6 196 2 16 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4214 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0475
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0443_0890 :
    rowColumnCheck integerGrams directData pair0443 890 = true :=
  row_decoded_column integerGrams directData pair0443 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443 pair0890 6 62 14 57 0 0 0 0 0 pair_query0443.permutations pair_query0890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0443 pair0890 443 890 216 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0890 holo_map216 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14
    57 62 68 1 22 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0889 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 57 14 62 156 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 57 6 156 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4168 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 14 6 68 1 19 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4211 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0792 (by decide +kernel) )) scalar065_10)

theorem coefficient_0443_0943 :
    rowColumnCheck integerGrams directData pair0443 943 = true :=
  row_decoded_column integerGrams directData pair0443 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0943 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443
    pair0943 6 62 15 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0443.permutations pair_query0943.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0443 pair0943 443 943 216 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0943
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 58 62 76 2 22 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0417 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    58 15 62 148 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0460 ordered_query1067 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 58 6 148 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4169
    ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 15 6 76 2 16 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4212 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0475
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0443_1886 :
    rowColumnCheck integerGrams directData pair0443 1886 = true :=
  row_decoded_column integerGrams directData pair0443 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair1886 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0443
    pair1886 6 62 39 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0443.permutations pair_query1886.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0443 pair1886 443 1886 216 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0443 pair_query1886
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 53 62 5 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0441 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 53 39 62 221 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0455 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 53 6 221 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4193 ordered_query3557
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 39 6 5 2 26 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4207 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) )) scalar056_06)

theorem coefficient_0443_1984 :
    rowColumnCheck integerGrams directData pair0443 1984 = true :=
  row_decoded_column integerGrams directData pair0443 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair1984 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0443 pair1984 6 62 43 49 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0443.permutations
    pair_query1984.permutations (row_hnum_of_cached_queries integerGrams directData pair0443 pair1984 443 1984 216 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0443
    pair_query1984 holo_map216 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 49 62 205 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0445 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    49 43 62 21 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0451 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 49 6 21 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4197
    ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 43 6 205 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4203 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0444_0193 :
    rowColumnCheck integerGrams directData pair0444 193 = true :=
  row_decoded_column integerGrams directData pair0444 pair0193 193 pair_query0193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0193 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444 pair0193 6 63 2 62 0 0 0 0 0 pair_query0444.permutations pair_query0193.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0444 pair0193 444 193 220 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0193 holo_map220 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    62 63 4 1 12 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0509 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 62 2 63 216 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0464 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 62 6 216 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4223 ordered_query4160 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 2 6 4 1 39 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1562 (by decide +kernel) )) scalar065_10)

theorem coefficient_0444_0444 :
    rowColumnCheck integerGrams directData pair0444 444 = true :=
  row_decoded_column integerGrams directData pair0444 pair0444 444 pair_query0444.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0444 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444
    pair0444 6 63 6 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0444.permutations pair_query0444.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0444 pair0444 444 444 220 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0444 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 63 63 0 0 6 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0465 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 63 6
    63 220 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0465 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 63 6 220 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4227
    ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 6 6 0 0 63 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4227 (by decide +kernel) )) scalar056_13)

theorem coefficient_0444_0559 :
    rowColumnCheck integerGrams directData pair0444 559 = true :=
  row_decoded_column integerGrams directData pair0444 pair0559 559 pair_query0559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0559 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444 pair0559 6 63 8 59 0 0 0 0 0 pair_query0444.permutations pair_query0559.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0444 pair0559 444 559 220 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0559 holo_map220 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8
    59 63 200 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 59 8 63 20 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 59 6 20 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 8 6 200 2 16 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4280 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_0444_0618 :
    rowColumnCheck integerGrams directData pair0444 618 = true :=
  row_decoded_column integerGrams directData pair0444 pair0618 618 pair_query0618.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0618 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444
    pair0618 6 63 9 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0444.permutations pair_query0618.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0444 pair0618 444 618 220 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0618
    holo_map220 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 60 63 192 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 9 63 28 3 3 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0462 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 60 6 28 3 13 10 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4230 ordered_query4026 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 9 6 192 2 16 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4281 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) )) scalar056_06)

theorem coefficient_0444_0672 :
    rowColumnCheck integerGrams directData pair0444 672 = true :=
  row_decoded_column integerGrams directData pair0444 pair0672 672 pair_query0672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0672 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444 pair0672 6 63 10 57 0 0 0 0 0 pair_query0444.permutations pair_query0672.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0444 pair0672 444 672 220 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0672 holo_map220 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10
    57 63 64 1 32 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 57 10 63 156 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 57 6 156 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4231 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 10 6 64 1 19 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0782 (by decide +kernel) )) scalar065_10)

theorem coefficient_0444_0729 :
    rowColumnCheck integerGrams directData pair0444 729 = true :=
  row_decoded_column integerGrams directData pair0444 pair0729 729 pair_query0729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0729 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0444 pair0729 6 63 11 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0444.permutations
    pair_query0729.permutations (row_hnum_of_cached_queries integerGrams directData pair0444 pair0729 444 729 220 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0444
    pair_query0729 holo_map220 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 58 63 72 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    58 11 63 148 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0460 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 58 6 148 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4232
    ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 11 6 72 2 16 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4279 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0444_0894 :
    rowColumnCheck integerGrams directData pair0444 894 = true :=
  row_decoded_column integerGrams directData pair0444 pair0894 894 pair_query0894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0894 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444
    pair0894 6 63 14 61 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0444.permutations pair_query0894.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0444 pair0894 444 894 220 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0894
    holo_map220 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 61 63 68 1 22 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0416 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    61 14 63 152 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0463 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 61 6 152 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4235 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 61 14 6 68 1 39 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1592 (by decide +kernel) )) scalar036_01)

theorem coefficient_0444_1885 :
    rowColumnCheck integerGrams directData pair0444 1885 = true :=
  row_decoded_column integerGrams directData pair0444 pair1885 1885 pair_query1885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair1885 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0444 pair1885 6 63 39 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0444.permutations
    pair_query1885.permutations (row_hnum_of_cached_queries integerGrams directData pair0444 pair1885 444 1885 220 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0444
    pair_query1885 holo_map220 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 52 63 5 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0441 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    52 39 63 217 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0454 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 52 6 217 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4260 ordered_query3490 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    52 39 6 5 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4273 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) )) scalar056_02)

theorem coefficient_0444_1960 :
    rowColumnCheck integerGrams directData pair0444 1960 = true :=
  row_decoded_column integerGrams directData pair0444 pair1960 1960 pair_query1960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair1960 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0444
    pair1960 6 63 42 49 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0444.permutations pair_query1960.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0444 pair1960 444 1960 220 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0444 pair_query1960
    holo_map220 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 49 63 201 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0444 ordered_query3346 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    49 42 63 21 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0451 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 49 6 21 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4263
    ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 49 42 6 201 3 17 12 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4270 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0445_0445 :
    rowColumnCheck integerGrams directData pair0445 445 = true :=
  row_decoded_column integerGrams directData pair0445 pair0445 445 pair_query0445.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0445 pair0445 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0445
    pair0445 6 64 6 64 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0445.permutations pair_query0445.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0445 pair0445 445 445 158 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0445 pair_query0445 holo_map158 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 64 64 0 0 6 64 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 64 6 64 158 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0466 ordered_query0466 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 6 64 6 158 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4294 ordered_query4294 mixed_map158
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 6 6 0 0 64 6 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4352 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4294 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0445_1096 :
    rowColumnCheck integerGrams directData pair0445 1096 = true :=
  row_decoded_column integerGrams directData pair0445 pair1096 1096 pair_query1096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0445 pair1096 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0445
    pair1096 6 64 18 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0445.permutations pair_query1096.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0445 pair1096 445 1096 158 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0445 pair_query1096 holo_map158
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 61 64 6 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0420 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 18 64 152 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0463 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 61 6 152 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4306
    ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 18 6 6 2 16 12 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4349 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0445_1189 :
    rowColumnCheck integerGrams directData pair0445 1189 = true :=
  row_decoded_column integerGrams directData pair0445 pair1189 1189 pair_query1189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0445 pair1189 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0445
    pair1189 6 64 20 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0445.permutations pair_query1189.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0445 pair1189 445 1189 158 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0445 pair_query1189 holo_map158
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 59 64 138 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0422 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 20 64 20 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0461 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 59 6 20 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4308
    ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 20 6 138 2 16 11
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4347 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0446_0446 :
    rowColumnCheck integerGrams directData pair0446 446 = true :=
  row_decoded_column integerGrams directData pair0446 pair0446 446 pair_query0446.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0446 pair0446 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0446
    pair0446 6 65 6 65 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0446.permutations pair_query0446.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0446 pair0446 446 446 190 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0446 pair_query0446 holo_map190 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 65 65 0 0 6 65 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 65 6 65 190 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0467 ordered_query0467 mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 6 65 6 190 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4361 ordered_query4361 mixed_map190
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 6 6 0 0 65 6 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4420 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4361 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0446_1411 :
    rowColumnCheck integerGrams directData pair0446 1411 = true :=
  row_decoded_column integerGrams directData pair0446 pair1411 1411 pair_query1411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0446 pair1411 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0446
    pair1411 6 65 25 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0446.permutations pair_query1411.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0446 pair1411 446 1411 190 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0446 pair_query1411 holo_map190
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 61 65 38 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0427 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 25 65 152 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0463 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 61 6 152 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4380
    ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 25 6 38 2 16 12 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4416 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0446_1490 :
    rowColumnCheck integerGrams directData pair0446 1490 = true :=
  row_decoded_column integerGrams directData pair0446 pair1490 1490 pair_query1490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0446 pair1490 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0446
    pair1490 6 65 27 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0446.permutations pair_query1490.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0446 pair1490 446 1490 190 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0446 pair_query1490 holo_map190
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 59 65 170 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0429 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 27 65 20 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0461 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 59 6 20 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4382
    ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 27 6 170 2 16 11
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4414 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0447_0447 :
    rowColumnCheck integerGrams directData pair0447 447 = true :=
  row_decoded_column integerGrams directData pair0447 pair0447 447 pair_query0447.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0447 pair0447 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0447
    pair0447 6 66 6 66 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0447.permutations pair_query0447.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0447 pair0447 447 447 188 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0447 pair_query0447 holo_map188 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 66 66 0 0 6 66 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0468 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 66 6 66 188 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0468 ordered_query0468 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 6 66 6 188 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4428
    ordered_query4428 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 66 6 6 0 0 66 6 67 1
    1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4488 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4428 (by decide +kernel) )) scalar036_04)

theorem coefficient_0447_1677 :
    rowColumnCheck integerGrams directData pair0447 1677 = true :=
  row_decoded_column integerGrams directData pair0447 pair1677 1677 pair_query1677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0447 pair1677 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0447
    pair1677 6 66 32 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0447.permutations pair_query1677.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0447 pair1677 447 1677 188 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0447 pair_query1677 holo_map188
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 61 66 36 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0434 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61
    32 66 152 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0463 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 61 6 152 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4454 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 61 32 6 36 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4483 ordered_query2150 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) )) scalar036_00)

theorem coefficient_0447_1742 :
    rowColumnCheck integerGrams directData pair0447 1742 = true :=
  row_decoded_column integerGrams directData pair0447 pair1742 1742 pair_query1742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0447 pair1742 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0447
    pair1742 6 66 34 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0447.permutations pair_query1742.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0447 pair1742 447 1742 188 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0447 pair_query1742 holo_map188
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 59 66 168 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0436 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59
    34 66 20 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0461 ordered_query2344 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34 59 6 20 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4456 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 59 34 6 168 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4481 ordered_query2284 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
