/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch004.coefficient_1709_1676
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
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

theorem coefficient_1709_1676 :
    rowColumnCheck integerGrams directData pair1709 1676 = true :=
  row_decoded_column integerGrams directData pair1709 pair1676 1676 pair_query1676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1709 pair1676 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1709
    pair1676 33 59 32 60 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1709.permutations pair_query1676.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1709 pair1676 1709 1676 56 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1709 pair_query1676 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 60 59 8 1 36 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2243 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 60 32 59 48 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2271 ordered_query2203 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 32 60 33 48 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3985
    ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 32 33 8 1 29 26 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4013 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1186
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1709_1709 :
    rowColumnCheck integerGrams directData pair1709 1709 = true :=
  row_decoded_column integerGrams directData pair1709 pair1709 1709 pair_query1709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1709 pair1709 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1709
    pair1709 33 59 33 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1709.permutations pair_query1709.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1709 pair1709 1709 1709 56 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1709 pair_query1709 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 59 59 0 0 33 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 59
    33 59 56 3 4 4 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2270 ordered_query2270 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 33 59 33 56 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3986 ordered_query3986 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 59 33 33 0 0 59 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3986 (by decide +kernel) )) scalar056_13)

theorem coefficient_1709_1861 :
    rowColumnCheck integerGrams directData pair1709 1861 = true :=
  row_decoded_column integerGrams directData pair1709 pair1861 1861 pair_query1861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1709 pair1861 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1709
    pair1861 33 59 38 56 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1709.permutations pair_query1861.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1709 pair1861 1709 1861 56 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1709 pair_query1861 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 38 56 59 169 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2249 ordered_query3811 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 56
    38 59 145 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2267 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 56 33 145 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3991
    ordered_query3785 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 56 38 33 169 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4009 ordered_query2579 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0297 (by decide +kernel) )) scalar056_05)

theorem coefficient_1709_2049 :
    rowColumnCheck integerGrams directData pair1709 2049 = true :=
  row_decoded_column integerGrams directData pair1709 pair2049 2049 pair_query2049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1709 pair2049 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1709 pair2049 33 59 46 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1709.permutations
    pair_query2049.permutations (row_hnum_of_cached_queries integerGrams directData pair1709 pair2049 1709 2049 56 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1709
    pair_query2049 holo_map056 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 46 48 59 129 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2257 ordered_query3275 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    48 46 59 185 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2259 ordered_query3141 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 46 48 33 185 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3999 ordered_query3249 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 48 46 33 129 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4001 ordered_query3115 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) )) scalar056_02)

theorem coefficient_1710_0066 :
    rowColumnCheck integerGrams directData pair1710 66 = true :=
  row_decoded_column integerGrams directData pair1710 pair0066 66 pair_query0066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair0066 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1710 pair0066 33 60 0 66 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1710.permutations
    pair_query0066.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair0066 1710 66 48 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query0066 holo_map048 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 66 60 160 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2211 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 66 0 60 144 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2277 ordered_query0060 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 0 66 33 144 2 17 16 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4020 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 66 0 33 160 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4086 ordered_query0033
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_1710_1001 :
    rowColumnCheck integerGrams directData pair1710 1001 = true :=
  row_decoded_column integerGrams directData pair1710 pair1001 1001 pair_query1001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1001 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1710 pair1001 33 60 16 65 0 0 0 0 0 pair_query1710.permutations pair_query1001.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1710 pair1001 1710 1001 48 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1710 pair_query1001 holo_map048 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    16 65 60 162 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 65 16 60 146 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2276 ordered_query1132 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 16 65 33 146 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4036 ordered_query4388
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 16 33 162 2 7 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4085 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1710_1329 :
    rowColumnCheck integerGrams directData pair1710 1329 = true :=
  row_decoded_column integerGrams directData pair1710 pair1329 1329 pair_query1329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1710 pair1329 33 60 23 64 0 0 0 0 0 pair_query1710.permutations pair_query1329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1710 pair1329 1710 1329 48 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1710 pair_query1329 holo_map048 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    23 64 60 130 2 25 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2234 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 64 23 60 178 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2275 ordered_query1601 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 23 64 33 178 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4043 ordered_query4321
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 23 33 130 2 7 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4084 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1710_1602 :
    rowColumnCheck integerGrams directData pair1710 1602 = true :=
  row_decoded_column integerGrams directData pair1710 pair1602 1602 pair_query1602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1602 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1710 pair1602 33 60 30 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1710.permutations
    pair_query1602.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair1602 1710 1602 48 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query1602 holo_map048 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 57 60 128 1 16 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2241 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    57 30 60 176 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2268 ordered_query2070 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 30 57 33 176 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query4050 ordered_query3852 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 57 30 33 128 1 19 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4077 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0766 (by decide +kernel) )) scalar063_03)

theorem coefficient_1710_1639 :
    rowColumnCheck integerGrams directData pair1710 1639 = true :=
  row_decoded_column integerGrams directData pair1710 pair1639 1639 pair_query1639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1639 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1710 pair1639 33 60 31 58 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1710.permutations
    pair_query1639.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair1639 1710 1639 48 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query1639 holo_map048 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 58 60 136 1 36 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2242 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 58 31 60 184 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2269 ordered_query2137
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 31 58 33 184 3 10 9 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4051 ordered_query3919 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 31 33 136 1 39 26 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4078 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1586 (by decide +kernel) )) scalar063_00)

theorem coefficient_1710_1675 :
    rowColumnCheck integerGrams directData pair1710 1675 = true :=
  row_decoded_column integerGrams directData pair1710 pair1675 1675 pair_query1675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1675 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1710 pair1675 33 60 32 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1710.permutations
    pair_query1675.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair1675 1710 1675 48 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query1675 holo_map048 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 59 60 8 1 36 29 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2243 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1469 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    59 32 60 56 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2270 ordered_query2204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 32 59 33 56 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query4052 ordered_query3986 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 59 32 33 8 1 39 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4079 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1586 (by decide +kernel) )) scalar063_00)

theorem coefficient_1710_1710 :
    rowColumnCheck integerGrams directData pair1710 1710 = true :=
  row_decoded_column integerGrams directData pair1710 pair1710 1710 pair_query1710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1710 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1710
    pair1710 33 60 33 60 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1710.permutations pair_query1710.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1710 pair1710 1710 1710 48 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1710 pair_query1710 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 60 60 0 0 33 60 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 60
    33 60 48 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2271 ordered_query2271 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 33 60 33 48 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4053 ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 60 33 33 0 0 60 33 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4080 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4053 (by decide +kernel) )) scalar063_06)

theorem coefficient_1710_1744 :
    rowColumnCheck integerGrams directData pair1710 1744 = true :=
  row_decoded_column integerGrams directData pair1710 pair1744 1744 pair_query1744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1744 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1710 pair1744 33 60 34 61 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1710.permutations
    pair_query1744.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair1744 1710 1744 48 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query1744 holo_map048 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 61 60 132 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2245 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    61 34 60 180 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2272 ordered_query2338 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 34 61 33 180 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4054 ordered_query4120 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 61 34 33 132 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4081 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1710_1777 :
    rowColumnCheck integerGrams directData pair1710 1777 = true :=
  row_decoded_column integerGrams directData pair1710 pair1777 1777 pair_query1777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1777 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1710 pair1777 33 60 35 62 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1710.permutations
    pair_query1777.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair1777 1710 1777 48 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query1777 holo_map048 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 62 60 196 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2246 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    62 35 60 244 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2273 ordered_query2405 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 35 62 33 244 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4055 ordered_query4187 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 62 35 33 196 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4082 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1710_1809 :
    rowColumnCheck integerGrams directData pair1710 1809 = true :=
  row_decoded_column integerGrams directData pair1710 pair1809 1809 pair_query1809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1809 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1710 pair1809 33 60 36 63 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1710.permutations
    pair_query1809.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair1809 1710 1809 48 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query1809 holo_map048 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 63 60 192 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2247 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    63 36 60 240 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2274 ordered_query2472 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 36 63 33 240 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query4056 ordered_query4254 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 63 36 33 192 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4083 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1710_1832 :
    rowColumnCheck integerGrams directData pair1710 1832 = true :=
  row_decoded_column integerGrams directData pair1710 pair1832 1832 pair_query1832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair1832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1710 pair1832 33 60 37 56 0 0 0 0 0 pair_query1710.permutations pair_query1832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1710 pair1832 1710 1832 48 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1710 pair_query1832 holo_map048 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    33 37 56 60 161 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2248 ordered_query3812 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 33 56 37 60 145 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2267 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 56 33 145 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4057 ordered_query3785 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 56 37 33 161 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4076
    ordered_query2512 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_1710_2013 :
    rowColumnCheck integerGrams directData pair1710 2013 = true :=
  row_decoded_column integerGrams directData pair1710 pair2013 2013 pair_query2013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair2013 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1710 pair2013 33 60 44 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1710.permutations
    pair_query2013.permutations (row_hnum_of_cached_queries integerGrams directData pair1710 pair2013 1710 2013 48 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1710
    pair_query2013 holo_map048 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 44 55 60 163 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2255 ordered_query3745 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    55 44 60 147 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2266 ordered_query3008 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 44 55 33 147 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4064
    ordered_query3718 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 55 44 33 163 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4075 ordered_query2981 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1710_2034 :
    rowColumnCheck integerGrams directData pair1710 2034 = true :=
  row_decoded_column integerGrams directData pair1710 pair2034 2034 pair_query2034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair2034 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1710
    pair2034 33 60 45 54 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1710.permutations pair_query2034.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1710 pair2034 1710 2034 48 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1710 pair_query2034 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 45 54 60 131 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2256 ordered_query3678 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 54 45 60 179 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2265 ordered_query3075 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 45 54 33 179 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4065 ordered_query3651
    mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 54 45 33 131 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4074 ordered_query3048 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_1710_2048 :
    rowColumnCheck integerGrams directData pair1710 2048 = true :=
  row_decoded_column integerGrams directData pair1710 pair2048 2048 pair_query2048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1710 pair2048 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1710 pair2048 33 60 46 47 0 0 0 0 0 pair_query1710.permutations pair_query2048.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1710 pair2048 1710 2048 48 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1710 pair_query2048 holo_map048 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    33 46 47 60 129 2 7 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2257 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 47 46 60 177 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2258 ordered_query3142 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 46 47 33 177 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4066 ordered_query3182
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 46 33 129 2 25 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4067 ordered_query3115 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )) scalar065_10)

theorem coefficient_1711_0507 :
    rowColumnCheck integerGrams directData pair1711 507 = true :=
  row_decoded_column integerGrams directData pair1711 pair0507 507 pair_query0507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1711 pair0507 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1711
    pair0507 33 61 7 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1711.permutations pair_query0507.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1711 pair0507 1711 507 180 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1711 pair_query0507 holo_map180
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 66 61 36 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2218 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66
    7 61 144 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2277 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 66 33 144 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4094 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 66 7 33 36 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4153 ordered_query0502 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0200 (by decide +kernel) )) scalar036_00)

theorem coefficient_1711_1711 :
    rowColumnCheck integerGrams directData pair1711 1711 = true :=
  row_decoded_column integerGrams directData pair1711 pair1711 1711 pair_query1711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1711 pair1711 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1711
    pair1711 33 61 33 61 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1711.permutations pair_query1711.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1711 pair1711 1711 1711 180 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1711 pair_query1711 holo_map180
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 61 61 0 0 33 61 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 61
    33 61 180 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2272 ordered_query2272 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 33 61 33 180 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4120 ordered_query4120 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 33 33 0 0 61 33 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4148 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4120 (by decide +kernel) )) scalar036_04)

theorem coefficient_1711_1743 :
    rowColumnCheck integerGrams directData pair1711 1743 = true :=
  row_decoded_column integerGrams directData pair1711 pair1743 1743 pair_query1743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1711 pair1743 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1711
    pair1743 33 61 34 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1711.permutations pair_query1743.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1711 pair1743 1711 1743 180 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1711 pair_query1743 holo_map180
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 60 61 132 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2245 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 60 34 61 48 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2271 ordered_query2339 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 34 60 33 48 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4121
    ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 34 33 132 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4147 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1712_0737 :
    rowColumnCheck integerGrams directData pair1712 737 = true :=
  row_decoded_column integerGrams directData pair1712 pair0737 737 pair_query0737.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1712 pair0737 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1712
    pair0737 33 62 11 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1712.permutations pair_query0737.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1712 pair0737 1712 737 244 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1712 pair_query0737 holo_map244
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 66 62 100 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2222 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66
    11 62 144 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2277 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 66 33 144 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4165 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 66 11 33 100 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4220 ordered_query0770 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0200 (by decide +kernel) )) scalar036_00)

theorem coefficient_1712_1712 :
    rowColumnCheck integerGrams directData pair1712 1712 = true :=
  row_decoded_column integerGrams directData pair1712 pair1712 1712 pair_query1712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1712 pair1712 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1712
    pair1712 33 62 33 62 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1712.permutations pair_query1712.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1712 pair1712 1712 1712 244 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1712 pair_query1712 holo_map244
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 62 62 0 0 33 62 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 62
    33 62 244 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2273 ordered_query2273 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 33 62 33 244 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4187 ordered_query4187 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 33 33 0 0 62 33 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4216 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4187 (by decide +kernel) )) scalar036_04)

theorem coefficient_1712_1775 :
    rowColumnCheck integerGrams directData pair1712 1775 = true :=
  row_decoded_column integerGrams directData pair1712 pair1775 1775 pair_query1775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1712 pair1775 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1712
    pair1775 33 62 35 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1712.permutations pair_query1775.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1712 pair1775 1712 1775 244 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1712 pair_query1775 holo_map244
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 60 62 196 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2246 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 60 35 62 48 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2271 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 35 60 33 48 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4189
    ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 35 33 196 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4214 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1713_0951 :
    rowColumnCheck integerGrams directData pair1713 951 = true :=
  row_decoded_column integerGrams directData pair1713 pair0951 951 pair_query0951.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1713 pair0951 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1713
    pair0951 33 63 15 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1713.permutations pair_query0951.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1713 pair0951 1713 951 240 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1713 pair_query0951 holo_map240
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 66 63 96 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2226 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66
    15 63 144 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2277 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 66 33 144 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4236 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 66 15 33 96 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4287 ordered_query1038 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0200 (by decide +kernel) )) scalar036_00)

theorem coefficient_1713_1713 :
    rowColumnCheck integerGrams directData pair1713 1713 = true :=
  row_decoded_column integerGrams directData pair1713 pair1713 1713 pair_query1713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1713 pair1713 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1713
    pair1713 33 63 33 63 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1713.permutations pair_query1713.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1713 pair1713 1713 1713 240 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1713 pair_query1713 holo_map240
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 63 63 0 0 33 63 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 63
    33 63 240 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2274 ordered_query2274 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 33 63 33 240 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4254 ordered_query4254 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 33 33 0 0 63 33 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4284 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4254 (by decide +kernel) )) scalar036_04)

theorem coefficient_1713_1806 :
    rowColumnCheck integerGrams directData pair1713 1806 = true :=
  row_decoded_column integerGrams directData pair1713 pair1806 1806 pair_query1806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1713 pair1806 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1713
    pair1806 33 63 36 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1713.permutations pair_query1806.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1713 pair1806 1713 1806 240 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1713 pair_query1806 holo_map240
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 60 63 192 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2247 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 60 36 63 48 2 4 7 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2271 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36 60 33 48 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4257
    ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 36 33 192 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4281 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1714_0260 :
    rowColumnCheck integerGrams directData pair1714 260 = true :=
  row_decoded_column integerGrams directData pair1714 pair0260 260 pair_query0260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair0260 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714 pair0260 33 64 3 65 0 0 0 0 0 pair_query1714.permutations pair_query0260.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1714 pair0260 1714 260 178 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1714 pair_query0260 holo_map178 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    3 65 64 32 1 13 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 65 3 64 146 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2276 ordered_query0265 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 3 65 33 146 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4291 ordered_query4388
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 3 33 32 1 39 3 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_1714_1149 :
    rowColumnCheck integerGrams directData pair1714 1149 = true :=
  row_decoded_column integerGrams directData pair1714 pair1149 1149 pair_query1149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1149 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714
    pair1149 33 64 19 66 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1714.permutations pair_query1149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1714 pair1149 1714 1149 178 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1714 pair_query1149
    holo_map178 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 66 64 34 1 33 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2230 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 66 19 64 144 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2277 ordered_query1337 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 66 33 144 2 14 16 28 1 1 9364787608797905409387662400
    9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4307 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 66 19 33 34 1 29 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4354 ordered_query1306
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1183 (by decide +kernel) )) scalar036_01)

theorem coefficient_1714_1325 :
    rowColumnCheck integerGrams directData pair1714 1325 = true :=
  row_decoded_column integerGrams directData pair1714 pair1325 1325 pair_query1325.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1325 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714 pair1325 33 64 23 60 0 0 0 0 0 pair_query1714.permutations pair_query1325.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1714 pair1325 1714 1325 178 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1714 pair_query1325 holo_map178 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    23 60 64 130 2 25 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2234 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 60 23 64 48 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2271 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 60 33 48 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4311 ordered_query4053
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 23 33 130 2 16 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4348 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_1714_1367 :
    rowColumnCheck integerGrams directData pair1714 1367 = true :=
  row_decoded_column integerGrams directData pair1714 pair1367 1367 pair_query1367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1367 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714
    pair1367 33 64 24 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1714.permutations pair_query1367.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1714 pair1367 1714 1367 178 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1714 pair_query1367
    holo_map178 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 59 64 138 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2235 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    59 24 64 56 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2270 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 59 33 56 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4312 ordered_query3986 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 59 24 33 138 2 16 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4347 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )) scalar056_06)

theorem coefficient_1714_1408 :
    rowColumnCheck integerGrams directData pair1714 1408 = true :=
  row_decoded_column integerGrams directData pair1714 pair1408 1408 pair_query1408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1408 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1714 pair1408 33 64 25 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1714.permutations
    pair_query1408.permutations (row_hnum_of_cached_queries integerGrams directData pair1714 pair1408 1714 1408 178 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1714
    pair_query1408 holo_map178 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 25 58 64 10 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2236 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    58 25 64 184 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2269 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 58 33 184 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4313 ordered_query3919 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 58 25 33 10 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4346 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )) scalar056_02)

theorem coefficient_1714_1448 :
    rowColumnCheck integerGrams directData pair1714 1448 = true :=
  row_decoded_column integerGrams directData pair1714 pair1448 1448 pair_query1448.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1448 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714 pair1448 33 64 26 57 0 0 0 0 0 pair_query1714.permutations pair_query1448.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1714 pair1448 1714 1448 178 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1714 pair_query1448 holo_map178 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    26 57 64 2 1 33 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2237 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 57 26 64 176 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2268 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 57 33 176 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4314 ordered_query3852
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 26 33 2 1 19 23 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4345 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_1714_1714 :
    rowColumnCheck integerGrams directData pair1714 1714 = true :=
  row_decoded_column integerGrams directData pair1714 pair1714 1714 pair_query1714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1714 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714
    pair1714 33 64 33 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1714.permutations pair_query1714.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1714 pair1714 1714 1714 178 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1714 pair_query1714 holo_map178
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 64 64 0 0 33 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 64
    33 64 178 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2275 ordered_query2275 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 33 64 33 178 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4321 ordered_query4321 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 64 33 33 0 0 64 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4321 (by decide +kernel) )) scalar056_13)

theorem coefficient_1714_1915 :
    rowColumnCheck integerGrams directData pair1714 1915 = true :=
  row_decoded_column integerGrams directData pair1714 pair1915 1915 pair_query1915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair1915 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1714
    pair1915 33 64 40 55 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1714.permutations pair_query1915.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1714 pair1915 1714 1915 178 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1714 pair_query1915
    holo_map178 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 40 55 64 33 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2251 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 55 40 64 147 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2266 ordered_query2744 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 40 55 33 147 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4328 ordered_query3718 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    55 40 33 33 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4343 ordered_query2713 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) )) scalar056_06)

theorem coefficient_1714_2030 :
    rowColumnCheck integerGrams directData pair1714 2030 = true :=
  row_decoded_column integerGrams directData pair1714 pair2030 2030 pair_query2030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1714 pair2030 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1714 pair2030 33 64 45 50 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1714.permutations
    pair_query2030.permutations (row_hnum_of_cached_queries integerGrams directData pair1714 pair2030 1714 2030 178 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1714
    pair_query2030 holo_map178 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 45 50 64 131 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2256 ordered_query3414 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    50 45 64 49 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2261 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 50 33 49 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4333 ordered_query3383 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 50 45 33 131 3 17 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4338 ordered_query3048 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_01)

theorem coefficient_1715_0259 :
    rowColumnCheck integerGrams directData pair1715 259 = true :=
  row_decoded_column integerGrams directData pair1715 pair0259 259 pair_query0259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair0259 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715 pair0259 33 65 3 64 0 0 0 0 0 pair_query1715.permutations pair_query0259.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1715 pair0259 1715 259 146 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1715 pair_query0259 holo_map146 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3
    64 65 32 1 13 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 64 3 65 178 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2275 ordered_query0266 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 3 64 33 178 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4358 ordered_query4321
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 3 33 32 1 29 3 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1163 (by decide +kernel) )) scalar065_10)

theorem coefficient_1715_0996 :
    rowColumnCheck integerGrams directData pair1715 996 = true :=
  row_decoded_column integerGrams directData pair1715 pair0996 996 pair_query0996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair0996 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715 pair0996 33 65 16 60 0 0 0 0 0 pair_query1715.permutations pair_query0996.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1715 pair0996 1715 996 146 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1715 pair_query0996 holo_map146 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16
    60 65 162 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 60 16 65 48 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2271 ordered_query1137 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 60 33 48 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4371 ordered_query4053
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 16 33 162 2 16 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4415 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_1715_1045 :
    rowColumnCheck integerGrams directData pair1715 1045 = true :=
  row_decoded_column integerGrams directData pair1715 pair1045 1045 pair_query1045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair1045 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1715 pair1045 33 65 17 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1715.permutations
    pair_query1045.permutations (row_hnum_of_cached_queries integerGrams directData pair1715 pair1045 1715 1045 146 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1715
    pair_query1045 holo_map146 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 59 65 170 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2228 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    59 17 65 56 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2270 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 59 33 56 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4372 ordered_query3986 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 59 17 33 170 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4414 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )) scalar056_02)

theorem coefficient_1715_1093 :
    rowColumnCheck integerGrams directData pair1715 1093 = true :=
  row_decoded_column integerGrams directData pair1715 pair1093 1093 pair_query1093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair1093 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715
    pair1093 33 65 18 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1715.permutations pair_query1093.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1715 pair1093 1715 1093 146 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1715 pair_query1093 holo_map146
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 58 65 42 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2229 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 58 18 65 184 3 4 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2269 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 58 33 184 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4373
    ordered_query3919 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 18 33 42 2 16 22
    28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4413 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1715_1140 :
    rowColumnCheck integerGrams directData pair1715 1140 = true :=
  row_decoded_column integerGrams directData pair1715 pair1140 1140 pair_query1140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair1140 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715 pair1140 33 65 19 57 0 0 0 0 0 pair_query1715.permutations pair_query1140.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1715 pair1140 1715 1140 146 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1715 pair_query1140 holo_map146 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19
    57 65 34 1 33 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 57 19 65 176 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2268 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 57 33 176 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4374 ordered_query3852
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 19 33 34 1 19 23 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4412 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_1715_1457 :
    rowColumnCheck integerGrams directData pair1715 1457 = true :=
  row_decoded_column integerGrams directData pair1715 pair1457 1457 pair_query1457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair1457 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715
    pair1457 33 65 26 66 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1715.permutations pair_query1457.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1715 pair1457 1715 1457 146 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1715 pair_query1457 holo_map146
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 66 65 2 1 33 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2237 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66
    26 65 144 2 7 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2277 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 66 33 144 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4381 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 66 26 33 2 1 29 23 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4421 ordered_query1775 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1183 (by decide +kernel) )) scalar036_01)

theorem coefficient_1715_1715 :
    rowColumnCheck integerGrams directData pair1715 1715 = true :=
  row_decoded_column integerGrams directData pair1715 pair1715 1715 pair_query1715.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair1715 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715
    pair1715 33 65 33 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1715.permutations pair_query1715.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1715 pair1715 1715 1715 146 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1715 pair_query1715 holo_map146
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 65 65 0 0 33 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 65
    33 65 146 3 6 6 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2276 ordered_query2276 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 33 65 33 146 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4388 ordered_query4388 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 65 33 33 0 0 65 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4388 (by decide +kernel) )) scalar056_13)

theorem coefficient_1715_1914 :
    rowColumnCheck integerGrams directData pair1715 1914 = true :=
  row_decoded_column integerGrams directData pair1715 pair1914 1914 pair_query1914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair1914 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1715 pair1914 33 65 40 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1715.permutations
    pair_query1914.permutations (row_hnum_of_cached_queries integerGrams directData pair1715 pair1914 1715 1914 146 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1715
    pair_query1914 holo_map146 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 40 54 65 33 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2251 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 54 40 65 179 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2265 ordered_query2745 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 40 54 33 179 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4395 ordered_query3651 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65
    54 40 33 33 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4409 ordered_query2713 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) )) scalar056_02)

theorem coefficient_1715_2008 :
    rowColumnCheck integerGrams directData pair1715 2008 = true :=
  row_decoded_column integerGrams directData pair1715 pair2008 2008 pair_query2008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1715 pair2008 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1715
    pair2008 33 65 44 50 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1715.permutations pair_query2008.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1715 pair2008 1715 2008 146 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1715 pair_query2008 holo_map146
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 44 50 65 163 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2255 ordered_query3415 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 50 44 65 49 2 4 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2261 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 50 33 49 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4399
    ordered_query3383 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 50 44 33 163 3 17 12
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4405 ordered_query2981 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1716_0060 :
    rowColumnCheck integerGrams directData pair1716 60 = true :=
  row_decoded_column integerGrams directData pair1716 pair0060 60 pair_query0060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0060 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1716 pair0060 33 66 0 60 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1716.permutations
    pair_query0060.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair0060 1716 60 144 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query0060 holo_map144 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 60 66 160 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2211 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 60 0 66 48 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2271 ordered_query0066 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 60 33 48 2 17 13 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4422 ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 60 0 33 160 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4482 ordered_query0033
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_1716_0125 :
    rowColumnCheck integerGrams directData pair1716 125 = true :=
  row_decoded_column integerGrams directData pair1716 pair0125 125 pair_query0125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0125 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1716 pair0125 33 66 1 59 0 0 0 0 0 pair_query1716.permutations pair_query0125.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1716 pair0125 1716 125 144 2 7 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1716 pair_query0125 holo_map144 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    1 59 66 168 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 59 1 66 56 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2270 ordered_query0133 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 1 59 33 56 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4423 ordered_query3986
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59 1 33 168 2 16 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4481 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1716_0189 :
    rowColumnCheck integerGrams directData pair1716 189 = true :=
  row_decoded_column integerGrams directData pair1716 pair0189 189 pair_query0189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1716 pair0189 33 66 2 58 0 0 0 0 0 pair_query1716.permutations pair_query0189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1716 pair0189 1716 189 144 2 7 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1716 pair_query0189 holo_map144 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    2 58 66 40 2 19 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2213 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 58 2 66 184 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2269 ordered_query0200 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 2 58 33 184 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4424 ordered_query3919
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 58 2 33 40 2 16 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4480 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1716_0252 :
    rowColumnCheck integerGrams directData pair1716 252 = true :=
  row_decoded_column integerGrams directData pair1716 pair0252 252 pair_query0252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0252 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1716 pair0252 33 66 3 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1716.permutations
    pair_query0252.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair0252 1716 252 144 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query0252 holo_map144 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 57 66 32 1 13 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2214 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 57 3 66 176 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2268 ordered_query0267 First066Data.first066_mixed_map176
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 57 33 176 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4425 ordered_query3852 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 57 3 33 32 1 19 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4479 ordered_query0234 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0763 (by decide +kernel) )) scalar063_03)

theorem coefficient_1716_0502 :
    rowColumnCheck integerGrams directData pair1716 502 = true :=
  row_decoded_column integerGrams directData pair1716 pair0502 502 pair_query0502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0502 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1716 pair0502 33 66 7 61 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1716.permutations
    pair_query0502.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair0502 1716 502 144 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query0502 holo_map144 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 61 66 36 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2218 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 61 7 66 180 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2272 ordered_query0535 First066Data.first066_mixed_map180
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 7 61 33 180 4 5 4 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4429 ordered_query4120 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 61 7 33 36 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4483 ordered_query0502
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_1716_0733 :
    rowColumnCheck integerGrams directData pair1716 733 = true :=
  row_decoded_column integerGrams directData pair1716 pair0733 733 pair_query0733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0733 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1716 pair0733 33 66 11 62 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1716.permutations
    pair_query0733.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair0733 1716 733 144 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query0733 holo_map144 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 62 66 100 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2222 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 62 11 66 244 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2273 ordered_query0803 First066Data.first066_mixed_map244
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 11 62 33 244 4 5 4 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4433 ordered_query4187 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 62 11 33 100 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4484 ordered_query0770
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_1716_0948 :
    rowColumnCheck integerGrams directData pair1716 948 = true :=
  row_decoded_column integerGrams directData pair1716 pair0948 948 pair_query0948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair0948 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1716 pair0948 33 66 15 63 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1716.permutations
    pair_query0948.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair0948 1716 948 144 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query0948 holo_map144 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 63 66 96 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2226 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 63 15 66 240 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2274 ordered_query1071 First066Data.first066_mixed_map240
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 15 63 33 240 4 5 4 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4437 ordered_query4254 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 63 15 33 96 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4485 ordered_query1038
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_1716_1147 :
    rowColumnCheck integerGrams directData pair1716 1147 = true :=
  row_decoded_column integerGrams directData pair1716 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1147 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1716 pair1147 33 66 19 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1716.permutations
    pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair1147 1716 1147 144 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 64 66 34 1 33 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2230 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 64 19 66 178 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2275 ordered_query1339
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 19 64 33 178 3 13 12 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4441 ordered_query4321 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 19 33 34 1 39 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4486 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583 (by decide +kernel) )) scalar063_00)

theorem coefficient_1716_1456 :
    rowColumnCheck integerGrams directData pair1716 1456 = true :=
  row_decoded_column integerGrams directData pair1716 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1456 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1716 pair1456 33 66 26 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1716.permutations
    pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair1456 1716 1456 144 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 65 66 2 1 33 29 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2237 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 65 26 66 146 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2276 ordered_query1808 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 26 65 33 146 3 13 12 18 1 1 (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4448 ordered_query4388 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 65 26 33 2 1 39 23 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4487 ordered_query1775
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583 (by decide +kernel) )) scalar063_00)

theorem coefficient_1716_1716 :
    rowColumnCheck integerGrams directData pair1716 1716 = true :=
  row_decoded_column integerGrams directData pair1716 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1716 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1716
    pair1716 33 66 33 66 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1716.permutations pair_query1716.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1716 pair1716 1716 1716 144 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1716 pair_query1716 holo_map144
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 66 66 0 0 33 66 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2244 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66
    33 66 144 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2277 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 66 33 144 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4455 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 33 33 0 0 66 33 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4488 ordered_query2244 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4455 (by decide +kernel) )) scalar063_06)

theorem coefficient_1716_1826 :
    rowColumnCheck integerGrams directData pair1716 1826 = true :=
  row_decoded_column integerGrams directData pair1716 pair1826 1826 pair_query1826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1826 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1716 pair1826 33 66 37 50 0 0 0 0 0 pair_query1716.permutations pair_query1826.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1716 pair1826 1716 1826 144 2 7 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1716 pair_query1826 holo_map144 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    33 37 50 66 161 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2248 ordered_query3416 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 33 50 37 66 49 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2261 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 50 33 49 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4459 ordered_query3383
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 50 37 33 161 3 17 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4472 ordered_query2512 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_1716_1854 :
    rowColumnCheck integerGrams directData pair1716 1854 = true :=
  row_decoded_column integerGrams directData pair1716 pair1854 1854 pair_query1854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1854 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1716 pair1854 33 66 38 49 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1716.permutations
    pair_query1854.permutations (row_hnum_of_cached_queries integerGrams directData pair1716 pair1854 1716 1854 144 2 7 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1716
    pair_query1854 holo_map144 holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 38 49 66 169 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2249 ordered_query3349 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 49 38 66 57 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2260 ordered_query2612 First066Data.first066_mixed_map057
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 38 49 33 57 3 17 9 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4460 ordered_query3316 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 49 38 33 169 3 17 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4471 ordered_query2579
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_02)

theorem coefficient_1716_1881 :
    rowColumnCheck integerGrams directData pair1716 1881 = true :=
  row_decoded_column integerGrams directData pair1716 pair1881 1881 pair_query1881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1881 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1716
    pair1881 33 66 39 48 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1716.permutations pair_query1881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1716 pair1881 1716 1881 144 2 7 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1716 pair_query1881 holo_map144
    holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 39 48 66 41 3 4 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2250 ordered_query3282 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 48
    39 66 185 3 4 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2259 ordered_query2679 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 39 48 33 185 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4461 ordered_query3249 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 48 39 33 41 3 17 9 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4470 ordered_query2646 First066Data.first066_mixed_map041
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_01)

theorem coefficient_1716_1907 :
    rowColumnCheck integerGrams directData pair1716 1907 = true :=
  row_decoded_column integerGrams directData pair1716 pair1907 1907 pair_query1907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1716 pair1907 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1716 pair1907 33 66 40 47 0 0 0 0 0 pair_query1716.permutations pair_query1907.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1716 pair1907 1716 1907 144 2 7 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1716 pair_query1907 holo_map144 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    33 40 47 66 33 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2251 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 47 40 66 177 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2258 ordered_query2746 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 40 47 33 177 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4462 ordered_query3182
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 40 33 33 2 25 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4469 ordered_query2713 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
