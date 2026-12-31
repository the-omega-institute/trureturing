/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch001.coefficient_1540_0402
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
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

theorem coefficient_1540_0402 :
    rowColumnCheck integerGrams directData pair1540 402 = true :=
  row_decoded_column integerGrams directData pair1540 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair0402 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1540 pair0402 29 32 6 21 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1540.permutations
    pair_query0402.permutations (row_hnum_of_cached_queries integerGrams directData pair1540 pair0402 1540 402 202 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1540
    pair_query0402 holo_map202 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 21 32 238 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1949 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 21 6 32 36 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1964 ordered_query0434
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 21 29 36 2 12 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2150 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 6 29 238 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2165
    ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1540_0635 :
    rowColumnCheck integerGrams directData pair1540 635 = true :=
  row_decoded_column integerGrams directData pair1540 pair0635 635 pair_query0635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair0635 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1540
    pair0635 29 32 10 20 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1540.permutations pair_query0635.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1540 pair0635 1540 635 202 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1540 pair_query0635 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 20 32 174 3 13 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1953 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 10 32 100 2 23 3 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1963 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 20 29 100 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2154
    ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 10 29 174 3 16 5
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2164 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1540_0744 :
    rowColumnCheck integerGrams directData pair1540 744 = true :=
  row_decoded_column integerGrams directData pair1540 pair0744 744 pair_query0744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair0744 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1540 pair0744 29 32 12 18 0 0 0 0 0 pair_query1540.permutations pair_query0744.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1540 pair0744 1540 744 202 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1540 pair_query0744 holo_map202 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12
    18 32 34 1 16 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 18 12 32 232 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1961 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 18 29 232 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 12 29 34 1 32 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query0833
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) )) scalar065_10)

theorem coefficient_1540_0799 :
    rowColumnCheck integerGrams directData pair1540 799 = true :=
  row_decoded_column integerGrams directData pair1540 pair0799 799 pair_query0799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair0799 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1540 pair0799 29 32 13 19 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1540.permutations
    pair_query0799.permutations (row_hnum_of_cached_queries integerGrams directData pair1540 pair0799 1540 799 202 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1540
    pair_query0799 holo_map202 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 19 32 42 2 13 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1956 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    19 13 32 224 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1962 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 19 29 224 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2157 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    19 13 29 42 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2163 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0732 (by decide +kernel) )) scalar056_02)

theorem coefficient_1540_0849 :
    rowColumnCheck integerGrams directData pair1540 849 = true :=
  row_decoded_column integerGrams directData pair1540 pair0849 849 pair_query0849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair0849 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1540 pair0849 29 32 14 16 0 0 0 0 0 pair_query1540.permutations pair_query0849.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1540 pair0849 1540 849 202 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1540 pair_query0849 holo_map202 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14
    16 32 170 2 13 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1957 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 16 14 32 96 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 16 29 96 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2158 ordered_query1101
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 14 29 170 2 25 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2160 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1540_0902 :
    rowColumnCheck integerGrams directData pair1540 902 = true :=
  row_decoded_column integerGrams directData pair1540 pair0902 902 pair_query0902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair0902 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1540
    pair0902 29 32 15 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1540.permutations pair_query0902.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1540 pair0902 1540 902 202 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1540 pair_query0902 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 17 32 162 2 13 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1958 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 15 32 104 3 15 4 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1960 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 17 29 104 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2159 ordered_query1168
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 15 29 162 2 26 4 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2161 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) )) scalar056_06)

theorem coefficient_1540_1386 :
    rowColumnCheck integerGrams directData pair1540 1386 = true :=
  row_decoded_column integerGrams directData pair1540 pair1386 1386 pair_query1386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair1386 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1540
    pair1386 29 32 25 36 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1540.permutations pair_query1386.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1540 pair1386 1540 1386 202 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1540 pair_query1386 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 36 32 200 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1968 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 25 32 2 1 26 22 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1979 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 36 29 2 1 32 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2169
    ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 25 29 200 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2180 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1540_1540 :
    rowColumnCheck integerGrams directData pair1540 1540 = true :=
  row_decoded_column integerGrams directData pair1540 pair1540 1540 pair_query1540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1540 pair1540 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1540
    pair1540 29 32 29 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1540.permutations pair_query1540.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1540 pair1540 1540 1540 202 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1540 pair_query1540 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 32 32 0 0 29 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1972 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1975 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32
    29 32 202 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1975 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 32 29 202 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2173
    ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 29 29 0 0 32 29 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2173 (by decide +kernel) )) scalar056_13)

theorem coefficient_1541_0217 :
    rowColumnCheck integerGrams directData pair1541 217 = true :=
  row_decoded_column integerGrams directData pair1541 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541 pair0217 29 33 3 22 0 0 0 0 0 pair_query1541.permutations pair_query0217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1541 pair0217 1541 217 194 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1541 pair_query0217 holo_map194 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3
    22 33 226 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 22 3 33 32 1 26 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 22 29 32 1 13 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1503
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 3 29 226 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2233 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1541_0462 :
    rowColumnCheck integerGrams directData pair1541 462 = true :=
  row_decoded_column integerGrams directData pair1541 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0462 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1541 pair0462 29 33 7 21 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1541.permutations
    pair_query0462.permutations (row_hnum_of_cached_queries integerGrams directData pair1541 pair0462 1541 462 194 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1541
    pair_query0462 holo_map194 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 21 33 230 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1950 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 21 7 33 36 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1964 ordered_query0502
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 21 29 36 2 13 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2218 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 7 29 230 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2232
    ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1541_0691 :
    rowColumnCheck integerGrams directData pair1541 691 = true :=
  row_decoded_column integerGrams directData pair1541 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0691 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541
    pair0691 29 33 11 20 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1541.permutations pair_query0691.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1541 pair0691 1541 691 194 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1541 pair_query0691 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 20 33 166 3 13 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1954 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 11 33 100 2 23 4 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1963 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 20 29 100 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2222
    ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 11 29 166 3 16 5
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2231 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1541_0745 :
    rowColumnCheck integerGrams directData pair1541 745 = true :=
  row_decoded_column integerGrams directData pair1541 pair0745 745 pair_query0745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0745 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541 pair0745 29 33 12 19 0 0 0 0 0 pair_query1541.permutations pair_query0745.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1541 pair0745 1541 745 194 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1541 pair_query0745 holo_map194 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12
    19 33 34 1 16 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 19 12 33 224 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1962 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 19 29 224 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2223 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 12 29 34 1 33 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query0833
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )) scalar065_10)

theorem coefficient_1541_0798 :
    rowColumnCheck integerGrams directData pair1541 798 = true :=
  row_decoded_column integerGrams directData pair1541 pair0798 798 pair_query0798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0798 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541
    pair0798 29 33 13 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1541.permutations pair_query0798.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1541 pair0798 1541 798 194 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1541 pair_query0798 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 18 33 42 2 13 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1956 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 13 33 232 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1961 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 18 29 232 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2224 ordered_query1235
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 13 29 42 2 27 4 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2229 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) )) scalar056_06)

theorem coefficient_1541_0850 :
    rowColumnCheck integerGrams directData pair1541 850 = true :=
  row_decoded_column integerGrams directData pair1541 pair0850 850 pair_query0850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0850 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1541 pair0850 29 33 14 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1541.permutations
    pair_query0850.permutations (row_hnum_of_cached_queries integerGrams directData pair1541 pair0850 1541 850 194 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1541
    pair_query0850 holo_map194 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 17 33 170 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1957 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    17 14 33 104 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1960 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 17 29 104 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2225
    ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 14 29 170 2 27 4 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2228 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1541_0901 :
    rowColumnCheck integerGrams directData pair1541 901 = true :=
  row_decoded_column integerGrams directData pair1541 pair0901 901 pair_query0901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair0901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541 pair0901 29 33 15 16 0 0 0 0 0 pair_query1541.permutations pair_query0901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1541 pair0901 1541 901 194 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1541 pair_query0901 holo_map194 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15
    16 33 162 2 13 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1958 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 16 15 33 96 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 16 29 96 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2226 ordered_query1101
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 15 29 162 2 25 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2227 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1541_1427 :
    rowColumnCheck integerGrams directData pair1541 1427 = true :=
  row_decoded_column integerGrams directData pair1541 pair1427 1427 pair_query1427.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair1427 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541
    pair1427 29 33 26 36 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1541.permutations pair_query1427.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1541 pair1427 1541 1427 194 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1541 pair_query1427 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 36 33 192 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1969 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 26 33 2 1 26 23 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1979 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 36 29 2 1 33 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2237
    ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 26 29 192 2 4 3 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2247 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1541_1541 :
    rowColumnCheck integerGrams directData pair1541 1541 = true :=
  row_decoded_column integerGrams directData pair1541 pair1541 1541 pair_query1541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1541 pair1541 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1541
    pair1541 29 33 29 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1541.permutations pair_query1541.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1541 pair1541 1541 1541 194 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1541 pair_query1541 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 33 33 0 0 29 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1972 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1976 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33
    29 33 194 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1976 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 33 29 194 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2240
    ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 29 29 0 0 33 29 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2240 (by decide +kernel) )) scalar056_13)

theorem coefficient_1542_0021 :
    rowColumnCheck integerGrams directData pair1542 21 = true :=
  row_decoded_column integerGrams directData pair1542 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0021 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1542
    pair0021 29 34 0 21 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1542.permutations pair_query0021.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1542 pair0021 1542 21 70 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1542 pair_query0021 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 21 34 98 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query1943 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 0 34 36 2 23 0 28 (-1)
    1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1964 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 21 29 36 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2278
    ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 0 29 98 2 27 0 28
    1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2299 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1542_0280 :
    rowColumnCheck integerGrams directData pair1542 280 = true :=
  row_decoded_column integerGrams directData pair1542 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0280 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1542 pair0280 29 34 4 22 0 0 0 0 0 pair_query1542.permutations pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1542 pair0280 1542 280 70 2 13 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1542 pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    29 4 22 34 102 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 22 4 34 32 1 26 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 22 29 32 1 14 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2282 ordered_query1503
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 4 29 102 2 26 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2300 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1542_0516 :
    rowColumnCheck integerGrams directData pair1542 516 = true :=
  row_decoded_column integerGrams directData pair1542 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0516 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair0516 29 34 8 16 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1542.permutations
    pair_query0516.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair0516 1542 516 70 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query0516 holo_map070 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 16 34 38 2 19 20 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1951 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    16 8 34 96 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1959 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 16 29 96 2 19 24 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2286 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 16 8 29 38 2 25 8 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2294 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_1542_0575 :
    rowColumnCheck integerGrams directData pair1542 575 = true :=
  row_decoded_column integerGrams directData pair1542 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0575 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair0575 29 34 9 17 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1542.permutations
    pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair0575 1542 575 70 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 17 34 46 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1952 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    17 9 34 104 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1960 ordered_query0637 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 17 29 104 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2287 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    17 9 29 46 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2295 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_1542_0633 :
    rowColumnCheck integerGrams directData pair1542 633 = true :=
  row_decoded_column integerGrams directData pair1542 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0633 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair0633 29 34 10 18 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1542.permutations
    pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair0633 1542 633 70 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 18 34 174 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1953 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    18 10 34 232 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1961 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 18 29 232 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2288 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    18 10 29 174 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2296 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_1542_0690 :
    rowColumnCheck integerGrams directData pair1542 690 = true :=
  row_decoded_column integerGrams directData pair1542 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0690 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair0690 29 34 11 19 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1542.permutations
    pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair0690 1542 690 70 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 19 34 166 3 13 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1954 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    19 11 34 224 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1962 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 19 29 224 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2289 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    19 11 29 166 3 17 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2297 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_1542_0746 :
    rowColumnCheck integerGrams directData pair1542 746 = true :=
  row_decoded_column integerGrams directData pair1542 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair0746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1542 pair0746 29 34 12 20 0 0 0 0 0 pair_query1542.permutations pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1542 pair0746 1542 746 70 2 13 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1542 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    29 12 20 34 34 1 16 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 12 34 100 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1963 ordered_query0838 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 20 29 100 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query2290 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20
    12 29 34 1 34 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2298 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_1542_1300 :
    rowColumnCheck integerGrams directData pair1542 1300 = true :=
  row_decoded_column integerGrams directData pair1542 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair1300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1542 pair1300 29 34 23 35 0 0 0 0 0 pair_query1542.permutations pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1542 pair1300 1542 1300 70 2 13 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1542 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    29 23 35 34 64 1 15 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0626 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 35 23 34 6 2 23 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1978 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 35 29 6 2 25 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2301 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 23 29 64 1 36 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query1570 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1445 (by decide +kernel) )) scalar065_10)

theorem coefficient_1542_1467 :
    rowColumnCheck integerGrams directData pair1542 1467 = true :=
  row_decoded_column integerGrams directData pair1542 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair1467 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1542 pair1467 29 34 27 36 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1542.permutations
    pair_query1467.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair1467 1542 1467 70 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1542 pair_query1467 holo_map070 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 36 34 68 1 35 36 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1970 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1436 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 36 27 34 2 1 26 24 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1979 ordered_query1843
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 36 29 2 1 34 36 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2305 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 27 29 68 1 26 25 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2314
    ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1065 (by decide +kernel) )) scalar056_11)

theorem coefficient_1542_1500 :
    rowColumnCheck integerGrams directData pair1542 1500 = true :=
  row_decoded_column integerGrams directData pair1542 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair1500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1542 pair1500 29 34 28 30 0 0 0 0 0 pair_query1542.permutations pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1542 pair1500 1542 1500 70 2 13 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1542 pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    29 28 30 34 4 1 35 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1406 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 30 28 34 66 2 21 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 30 29 66 2 27 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2306 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 28 29 4 1 16 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query1905 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0665 (by decide +kernel) )) scalar065_10)

theorem coefficient_1542_1542 :
    rowColumnCheck integerGrams directData pair1542 1542 = true :=
  row_decoded_column integerGrams directData pair1542 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair1542 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1542
    pair1542 29 34 29 34 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1542.permutations pair_query1542.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1542 pair1542 1542 1542 70 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1542 pair_query1542 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 34 34 0 0 29 34 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1972 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1977 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34
    29 34 70 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1977 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 34 29 70 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2307
    ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 29 29 0 0 34 29 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2307 (by decide +kernel) )) scalar056_15)

theorem coefficient_1542_1955 :
    rowColumnCheck integerGrams directData pair1542 1955 = true :=
  row_decoded_column integerGrams directData pair1542 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair1955 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair1955 29 34 42 44 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1542.permutations
    pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair1955 1542 1955 70 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 42 44 34 39 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1985 ordered_query2982 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    44 42 34 97 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1987 ordered_query2848 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 42 44 29 97 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2320 ordered_query2977 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 44 42 29 39 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2322 ordered_query2843 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1542_2160 :
    rowColumnCheck integerGrams directData pair1542 2160 = true :=
  row_decoded_column integerGrams directData pair1542 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair2160 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair2160 29 34 52 54 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1542.permutations
    pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair2160 1542 2160 70 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 52 54 34 55 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1995 ordered_query3652 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    54 52 34 113 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1997 ordered_query3518 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 52 54 29 113 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2330 ordered_query3647 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 54 52 29 55 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2332 ordered_query3513 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1542_2265 :
    rowColumnCheck integerGrams directData pair1542 2265 = true :=
  row_decoded_column integerGrams directData pair1542 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1542 pair2265 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1542 pair2265 29 34 62 64 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1542.permutations
    pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData pair1542 pair2265 1542 2265 70 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1542
    pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 62 64 34 54 3 4 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2005 ordered_query4322 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 64 62 34 112 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2007 ordered_query4188 First066Data.first066_mixed_map112
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 62 64 29 112 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2340 ordered_query4317 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 64 62 29 54 3 6 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2342 ordered_query4183
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1543_0020 :
    rowColumnCheck integerGrams directData pair1543 20 = true :=
  row_decoded_column integerGrams directData pair1543 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0020 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1543 pair0020 29 35 0 20 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1543.permutations
    pair_query0020.permutations (row_hnum_of_cached_queries integerGrams directData pair1543 pair0020 1543 20 6 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1543
    pair_query0020 holo_map006 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 20 35 98 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1943 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    20 0 35 100 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1963 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 20 29 100 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 20 0 29 98 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2365 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_1543_0274 :
    rowColumnCheck integerGrams directData pair1543 274 = true :=
  row_decoded_column integerGrams directData pair1543 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0274 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair0274 29 35 4 16 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1543.permutations pair_query0274.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair0274 1543 274 6 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0274 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 16 35 102 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1947 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 4 35 96 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1959 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 16 29 96 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2349
    ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 4 29 102 2 25 8 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2361 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1543_0337 :
    rowColumnCheck integerGrams directData pair1543 337 = true :=
  row_decoded_column integerGrams directData pair1543 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0337 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair0337 29 35 5 17 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1543.permutations pair_query0337.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair0337 1543 337 6 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0337 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 17 35 110 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1948 ordered_query1174 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 5 35 104 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1960 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 17 29 104 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2350 ordered_query1168
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 5 29 110 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2362 ordered_query0364 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_1543_0399 :
    rowColumnCheck integerGrams directData pair1543 399 = true :=
  row_decoded_column integerGrams directData pair1543 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0399 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair0399 29 35 6 18 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1543.permutations pair_query0399.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair0399 1543 399 6 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0399 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 18 35 238 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1949 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 6 35 232 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1961 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 18 29 232 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2351 ordered_query1235
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 6 29 238 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2363 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_1543_0460 :
    rowColumnCheck integerGrams directData pair1543 460 = true :=
  row_decoded_column integerGrams directData pair1543 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0460 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair0460 29 35 7 19 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1543.permutations pair_query0460.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair0460 1543 460 6 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0460 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 19 35 230 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1950 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 7 35 224 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1962 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 19 29 224 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2352 ordered_query1302
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 7 29 230 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2364 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_1543_0522 :
    rowColumnCheck integerGrams directData pair1543 522 = true :=
  row_decoded_column integerGrams directData pair1543 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0522 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543 pair0522 29 35 8 22 0 0 0 0 0 pair_query1543.permutations pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1543 pair0522 1543 522 6 2 13 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8
    22 35 38 2 19 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 22 8 35 32 1 26 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 22 29 32 1 15 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query1503
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 8 29 38 2 26 8 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2367 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1543_0747 :
    rowColumnCheck integerGrams directData pair1543 747 = true :=
  row_decoded_column integerGrams directData pair1543 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0747 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543 pair0747 29 35 12 21 0 0 0 0 0 pair_query1543.permutations pair_query0747.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1543 pair0747 1543 747 6 2 13 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0747 holo_map006 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12
    21 35 34 1 16 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0665 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 21 12 35 36 2 23 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1964 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 21 29 36 2 18 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query1436
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 12 29 34 1 35 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2366 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1406 (by decide +kernel) )) scalar065_10)

theorem coefficient_1543_1299 :
    rowColumnCheck integerGrams directData pair1543 1299 = true :=
  row_decoded_column integerGrams directData pair1543 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543 pair1299 29 35 23 34 0 0 0 0 0 pair_query1543.permutations pair_query1299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1543 pair1299 1543 1299 6 2 13 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1299 holo_map006 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    23 34 35 64 1 15 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0636 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 34 23 35 70 2 23 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1977 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 34 29 70 2 25 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 23 29 64 1 26 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query1570 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1045 (by decide +kernel) )) scalar065_10)

theorem coefficient_1543_1461 :
    rowColumnCheck integerGrams directData pair1543 1461 = true :=
  row_decoded_column integerGrams directData pair1543 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1461 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543 pair1461 29 35 27 30 0 0 0 0 0 pair_query1543.permutations pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1543 pair1461 1543 1461 6 2 13 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    27 30 35 68 1 35 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1406 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 30 27 35 66 2 21 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 30 29 66 2 26 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2372 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 27 29 68 1 16 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query1838
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0665 (by decide +kernel) )) scalar065_10)

theorem coefficient_1543_1506 :
    rowColumnCheck integerGrams directData pair1543 1506 = true :=
  row_decoded_column integerGrams directData pair1543 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1506 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1543 pair1506 29 35 28 36 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1543.permutations
    pair_query1506.permutations (row_hnum_of_cached_queries integerGrams directData pair1543 pair1506 1543 1506 6 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1543
    pair_query1506 holo_map006 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 36 35 4 1 35 36 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query1971 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    36 28 35 2 1 26 25 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1979 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 36 29 2 1 35 36 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1436 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 36 28 29 4 1 26 25 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2381 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1065 (by decide +kernel) )) scalar056_11)

theorem coefficient_1543_1543 :
    rowColumnCheck integerGrams directData pair1543 1543 = true :=
  row_decoded_column integerGrams directData pair1543 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1543 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair1543 29 35 29 35 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1543.permutations pair_query1543.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair1543 1543 1543 6 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1543 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 35 35 0 0 29 35 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1972 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1978 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35
    29 35 6 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1978 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 35 29 6 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2374
    ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 29 29 0 0 35 29 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2380 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2374 (by decide +kernel) )) scalar056_15)

theorem coefficient_1543_1930 :
    rowColumnCheck integerGrams directData pair1543 1930 = true :=
  row_decoded_column integerGrams directData pair1543 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1930 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair1930 29 35 41 44 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1543.permutations pair_query1930.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair1930 1543 1930 6 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1930 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 41 44 35 103 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1984 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 44 41 35 97 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1987 ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 41 44 29 97 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2386
    ordered_query2977 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44 41 29 103 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2389 ordered_query2776 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1543_2145 :
    rowColumnCheck integerGrams directData pair1543 2145 = true :=
  row_decoded_column integerGrams directData pair1543 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair2145 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair2145 29 35 51 54 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1543.permutations pair_query2145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair2145 1543 2145 6 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query2145 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 51 54 35 119 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1994 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 54 51 35 113 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1997 ordered_query3452 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 51 54 29 113 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2396
    ordered_query3647 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 51 29 119 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2399 ordered_query3446 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1543_2260 :
    rowColumnCheck integerGrams directData pair1543 2260 = true :=
  row_decoded_column integerGrams directData pair1543 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair2260 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1543
    pair2260 29 35 61 64 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1543.permutations pair_query2260.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1543 pair2260 1543 2260 6 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1543 pair_query2260 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 61 64 35 118 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2004 ordered_query4323 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 64
    61 35 112 3 5 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2007 ordered_query4122 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 61 64 29 112 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2406 ordered_query4317 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 64 61 29 118 3 6 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2409 ordered_query4116 First066Data.first066_mixed_map118
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_1544_0016 :
    rowColumnCheck integerGrams directData pair1544 16 = true :=
  row_decoded_column integerGrams directData pair1544 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0016 29 36 0 16 0 0 0 0 0 pair_query1544.permutations pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0016 1544 16 2 1 16 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 16
    36 98 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1943 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 16 0 36 96 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 16 29 96 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2412 ordered_query1101
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 0 29 98 2 25 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2428 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_0083 :
    rowColumnCheck integerGrams directData pair1544 83 = true :=
  row_decoded_column integerGrams directData pair1544 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0083 29 36 1 17 0 0 0 0 0 pair_query1544.permutations pair_query0083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0083 1544 83 2 1 16 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0083 holo_map002 holo_dim1 holo_nums1 entry_holo1_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 17
    36 106 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1944 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 17 1 36 104 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1960 ordered_query0103 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 1 17 29 104 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2413 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 1 29 106 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2429 ordered_query0096 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_0149 :
    rowColumnCheck integerGrams directData pair1544 149 = true :=
  row_decoded_column integerGrams directData pair1544 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0149 29 36 2 18 0 0 0 0 0 pair_query1544.permutations pair_query0149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0149 1544 149 2 1 16 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0149 holo_map002 holo_dim1 holo_nums1 entry_holo1_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2
    18 36 234 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 18 2 36 232 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1961 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 18 29 232 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2414 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 2 29 234 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2430 ordered_query0163 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_0214 :
    rowColumnCheck integerGrams directData pair1544 214 = true :=
  row_decoded_column integerGrams directData pair1544 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0214 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0214 29 36 3 19 0 0 0 0 0 pair_query1544.permutations pair_query0214.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0214 1544 214 2 1 16 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0214 holo_map002 holo_dim1 holo_nums1 entry_holo1_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3
    19 36 226 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 19 3 36 224 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1962 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 19 29 224 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2415 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 3 29 226 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2431 ordered_query0230 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_0278 :
    rowColumnCheck integerGrams directData pair1544 278 = true :=
  row_decoded_column integerGrams directData pair1544 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0278 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0278 29 36 4 20 0 0 0 0 0 pair_query1544.permutations pair_query0278.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0278 1544 278 2 1 16 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0278 holo_map002 holo_dim1 holo_nums1 entry_holo1_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4
    20 36 102 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 20 4 36 100 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1963 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 20 29 100 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2416 ordered_query1369
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 4 29 102 2 27 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2432 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_0521 :
    rowColumnCheck integerGrams directData pair1544 521 = true :=
  row_decoded_column integerGrams directData pair1544 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0521 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0521 29 36 8 21 0 0 0 0 0 pair_query1544.permutations pair_query0521.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0521 1544 521 2 1 16 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0521 holo_map002 holo_dim1 holo_nums1 entry_holo1_0325 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8
    21 36 38 2 19 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 21 8 36 36 2 23 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1964 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 21 29 36 2 19 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query1436
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 8 29 38 2 27 8 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2433 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_0748 :
    rowColumnCheck integerGrams directData pair1544 748 = true :=
  row_decoded_column integerGrams directData pair1544 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0748 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair0748 29 36 12 22 0 0 0 0 0 pair_query1544.permutations pair_query0748.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair0748 1544 748 2 1 16 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0748 holo_map002 holo_dim1 holo_nums1 entry_holo1_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12
    22 36 34 1 16 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0666 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 22 12 36 32 1 26 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 22 29 32 1 16 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2424 ordered_query1503
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0676 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 12 29 34 1 36 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2434 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1446 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_1295 :
    rowColumnCheck integerGrams directData pair1544 1295 = true :=
  row_decoded_column integerGrams directData pair1544 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1295 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair1295 29 36 23 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1544.permutations
    pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair1295 1544 1295 2 1 16 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 30 36 64 1 15 6 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query1966 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    30 23 36 66 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1973 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 30 29 66 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2435
    ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 23 29 64 1 16 5 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2442 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0645
    (by decide +kernel) )) scalar065_11)

theorem coefficient_1544_1339 :
    rowColumnCheck integerGrams directData pair1544 1339 = true :=
  row_decoded_column integerGrams directData pair1544 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1339 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair1339 29 36 24 31 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1544.permutations
    pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair1339 1544 1339 2 1 16 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 31 36 72 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1967 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    31 24 36 74 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1974 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 31 29 74 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2436
    ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 24 29 72 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2443 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1544_1382 :
    rowColumnCheck integerGrams directData pair1544 1382 = true :=
  row_decoded_column integerGrams directData pair1544 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1382 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair1382 29 36 25 32 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1544.permutations
    pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair1382 1544 1382 2 1 16 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 32 36 200 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1968 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    32 25 36 202 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1975 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 32 29 202 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2437
    ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 25 29 200 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2444 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1544_1424 :
    rowColumnCheck integerGrams directData pair1544 1424 = true :=
  row_decoded_column integerGrams directData pair1544 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1424 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair1424 29 36 26 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1544.permutations
    pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair1424 1544 1424 2 1 16 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 33 36 192 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1969 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    33 26 36 194 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1976 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 33 29 194 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2438
    ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 26 29 192 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2445 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1544_1465 :
    rowColumnCheck integerGrams directData pair1544 1465 = true :=
  row_decoded_column integerGrams directData pair1544 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1465 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair1465 29 36 27 34 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1544.permutations
    pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair1465 1544 1465 2 1 16 14 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 34 36 68 1 35 26 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1970 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1426 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    34 27 36 70 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1977 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 34 29 70 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2439 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    34 27 29 68 1 36 25 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2446 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1465 (by decide +kernel) )) scalar065_13)

theorem coefficient_1544_1505 :
    rowColumnCheck integerGrams directData pair1544 1505 = true :=
  row_decoded_column integerGrams directData pair1544 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1505 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair1505 29 36 28 35 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1544.permutations
    pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair1505 1544 1505 2 1 16 15 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 35 36 4 1 35 26 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1971 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1426 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    35 28 36 6 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1978 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 35 29 6 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2440
    ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 28 29 4 1 36 25 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2447 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1465
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1544_1544 :
    rowColumnCheck integerGrams directData pair1544 1544 = true :=
  row_decoded_column integerGrams directData pair1544 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1544 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544
    pair1544 29 36 29 36 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1544.permutations pair_query1544.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1544 pair1544 1544 1544 2 1 16 16 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query1544 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 36 36 0 0 29 36 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1972 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1979 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36
    29 36 2 1 26 26 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1979 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 36 29 2 1 36 36 40 1 1 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1476 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 36 29 29 0 0 36 29 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2448 ordered_query1972 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2441 (by decide +kernel) )) scalar065_14)

theorem coefficient_1544_1820 :
    rowColumnCheck integerGrams directData pair1544 1820 = true :=
  row_decoded_column integerGrams directData pair1544 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1820 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair1820 29 36 37 44 0 0 0 0 0 pair_query1544.permutations pair_query1820.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair1820 1544 1820 2 1 16 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query1820 holo_map002 holo_dim1 holo_nums1 entry_holo1_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 37
    44 36 99 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1980 ordered_query2984 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 44 37 36 97 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1987 ordered_query2515 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 37 44 29 97 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2449 ordered_query2977
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 44 37 29 99 3 6 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2456 ordered_query2508 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_2026 :
    rowColumnCheck integerGrams directData pair1544 2026 = true :=
  row_decoded_column integerGrams directData pair1544 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair2026 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair2026 29 36 45 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1544.permutations
    pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair2026 1544 2026 2 1 16 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0337 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 46 36 65 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1988 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    46 45 36 67 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1989 ordered_query3051 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 45 46 29 67 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2457
    ordered_query3111 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 45 29 65 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2458 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1544_2075 :
    rowColumnCheck integerGrams directData pair1544 2075 = true :=
  row_decoded_column integerGrams directData pair1544 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair2075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair2075 29 36 47 54 0 0 0 0 0 pair_query1544.permutations pair_query2075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair2075 1544 2075 2 1 16 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query2075 holo_map002 holo_dim1 holo_nums1 entry_holo1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 47
    54 36 115 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1990 ordered_query3654 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 54 47 36 113 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1997 ordered_query3185 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 47 54 29 113 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2459 ordered_query3647
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 54 47 29 115 3 6 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2466 ordered_query3178 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_2201 :
    rowColumnCheck integerGrams directData pair1544 2201 = true :=
  row_decoded_column integerGrams directData pair1544 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair2201 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair2201 29 36 55 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1544.permutations
    pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair2201 1544 2201 2 1 16 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0338 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 56 36 81 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query1998 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    56 55 36 83 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1999 ordered_query3721 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 55 56 29 83 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2467
    ordered_query3781 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 55 29 81 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2468 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_1544_2230 :
    rowColumnCheck integerGrams directData pair1544 2230 = true :=
  row_decoded_column integerGrams directData pair1544 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair2230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1544 pair2230 29 36 57 64 0 0 0 0 0 pair_query1544.permutations pair_query2230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1544 pair2230 1544 2230 2 1 16 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1544 pair_query2230 holo_map002 holo_dim1 holo_nums1 entry_holo1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 57
    64 36 114 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2000 ordered_query4324 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 64 57 36 112 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2007 ordered_query3855 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 57 64 29 112 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2469 ordered_query4317
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 64 57 29 114 3 6 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2476 ordered_query3848 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1544_2276 :
    rowColumnCheck integerGrams directData pair1544 2276 = true :=
  row_decoded_column integerGrams directData pair1544 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair2276 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1544 pair2276 29 36 65 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1544.permutations
    pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData pair1544 pair2276 1544 2276 2 1 16 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query1544
    pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 65 66 36 80 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query2008 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 66 65 36 82 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2009 ordered_query4391 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 65 66 29 82 3 6 13 18 1 1 (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2477 ordered_query4451 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 66 65 29 80 2 7 15 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2478 ordered_query4384
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211 (by decide +kernel) )) scalar065_12)

theorem coefficient_1545_0771 :
    rowColumnCheck integerGrams directData pair1545 771 = true :=
  row_decoded_column integerGrams directData pair1545 pair0771 771 pair_query0771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1545 pair0771 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1545
    pair0771 29 37 12 45 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1545.permutations pair_query0771.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1545 pair0771 1545 771 99 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1545 pair_query0771 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 45 37 34 1 16 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1955 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45
    12 37 65 2 6 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1988 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 45 29 65 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2491
    ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 12 29 34 1 7 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2524 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0286 (by decide +kernel) )) scalar036_02)

theorem coefficient_1545_1267 :
    rowColumnCheck integerGrams directData pair1545 1267 = true :=
  row_decoded_column integerGrams directData pair1545 pair1267 1267 pair_query1267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1545 pair1267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1545 pair1267 29 37 22 46 0 0 0 0 0 pair_query1545.permutations pair_query1267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1545 pair1267 1545 1267 99 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1545 pair_query1267 holo_map099 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    22 46 37 32 1 26 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 29 46 22 37 67 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1989 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 46 29 67 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2501 ordered_query3111 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 22 29 32 1 7 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query1503
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_1545_1308 :
    rowColumnCheck integerGrams directData pair1545 1308 = true :=
  row_decoded_column integerGrams directData pair1545 pair1308 1308 pair_query1308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1545 pair1308 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1545
    pair1308 29 37 23 43 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1545.permutations pair_query1308.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1545 pair1308 1545 1308 99 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1545 pair_query1308 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 43 37 64 1 15 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1966 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 43 23 37 35 2 7 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1986 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 23 43 29 35 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2502
    ordered_query2910 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 23 29 64 1 7 5 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0285
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1545_1473 :
    rowColumnCheck integerGrams directData pair1545 1473 = true :=
  row_decoded_column integerGrams directData pair1545 pair1473 1473 pair_query1473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1545 pair1473 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1545 pair1473 29 37 27 42 0 0 0 0 0 pair_query1545.permutations pair_query1473.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1545 pair1473 1545 1473 99 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1545 pair_query1473 holo_map099 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    27 42 37 68 1 35 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1417 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 42 27 37 39 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1985 ordered_query1846 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 27 42 29 39 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2506 ordered_query2843 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 27 29 68 1 7 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1838 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0305 (by decide +kernel) )) scalar065_10)

theorem coefficient_1545_1511 :
    rowColumnCheck integerGrams directData pair1545 1511 = true :=
  row_decoded_column integerGrams directData pair1545 pair1511 1511 pair_query1511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1545 pair1511 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1545 pair1511 29 37 28 41 0 0 0 0 0 pair_query1545.permutations pair_query1511.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1545 pair1511 1545 1511 99 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1545 pair_query1511 holo_map099 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    28 41 37 4 1 35 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1417 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 41 28 37 103 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1984 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 28 41 29 103 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2507 ordered_query2776 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 28 29 4 1 7 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query1905 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0305 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
