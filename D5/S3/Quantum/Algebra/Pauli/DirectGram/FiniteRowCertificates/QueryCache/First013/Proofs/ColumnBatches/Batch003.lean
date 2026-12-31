/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch003.coefficient_0807_0807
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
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

theorem coefficient_0807_0807 :
    rowColumnCheck integerGrams directData pair0807 807 = true :=
  row_decoded_column integerGrams directData pair0807 pair0807 807 pair_query0807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair0807 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807
    pair0807 13 27 13 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0807.permutations pair_query0807.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0807 pair0807 807 807 110 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0807 pair_query0807 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 27 27 0 0 13 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0898 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27
    13 27 110 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0898 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 27 13 110 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1822
    ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 13 13 0 0 27 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1822 (by decide +kernel) )) scalar056_13)

theorem coefficient_0807_1021 :
    rowColumnCheck integerGrams directData pair0807 1021 = true :=
  row_decoded_column integerGrams directData pair0807 pair1021 1021 pair_query1021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair1021 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0807 pair1021 13 27 17 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0807.permutations
    pair_query1021.permutations (row_hnum_of_cached_queries integerGrams directData pair0807 pair1021 807 1021 110 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0807
    pair_query1021 holo_map110 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 35 27 66 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0888 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    35 17 27 44 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0906 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 35 13 44 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1826
    ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 17 13 66 2 23 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1844 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0807_1207 :
    rowColumnCheck integerGrams directData pair0807 1207 = true :=
  row_decoded_column integerGrams directData pair0807 pair1207 1207 pair_query1207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0807 pair1207 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0807
    pair1207 13 27 21 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0807.permutations pair_query1207.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0807 pair1207 807 1207 110 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0807 pair_query1207
    holo_map110 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 31 27 14 3 6 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0892 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    31 21 27 96 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 31 13 96 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1830 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 31 21 13 14 3 15 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1840 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_0808_0093 :
    rowColumnCheck integerGrams directData pair0808 93 = true :=
  row_decoded_column integerGrams directData pair0808 pair0093 93 pair_query0093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808 pair0093 13 28 1 27 0 0 0 0 0 pair_query0808.permutations pair_query0093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0808 pair0093 808 93 46 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0808 pair_query0093 holo_map046 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 27
    28 64 1 11 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 27 1 28 110 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0898 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 27 13 110 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 1 13 64 1 25 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) )) scalar065_10)

theorem coefficient_0808_0282 :
    rowColumnCheck integerGrams directData pair0808 282 = true :=
  row_decoded_column integerGrams directData pair0808 pair0282 282 pair_query0282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0282 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808 pair0282 13 28 4 24 0 0 0 0 0 pair_query0808.permutations pair_query0282.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0808 pair0282 808 282 46 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0808 pair_query0282 holo_map046 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 24
    28 76 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 24 4 28 98 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query0296 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 24 13 98 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 4 13 76 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0808_0343 :
    rowColumnCheck integerGrams directData pair0808 343 = true :=
  row_decoded_column integerGrams directData pair0808 pair0343 343 pair_query0343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0343 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808 pair0343 13 28 5 23 0 0 0 0 0 pair_query0808.permutations pair_query0343.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0808 pair0343 808 343 46 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0808 pair_query0343 holo_map046 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 23
    28 68 1 31 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 23 5 28 106 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 23 13 106 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1881 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 5 13 68 1 15 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )) scalar065_10)

theorem coefficient_0808_0407 :
    rowColumnCheck integerGrams directData pair0808 407 = true :=
  row_decoded_column integerGrams directData pair0808 pair0407 407 pair_query0407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0407 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0808 pair0407 13 28 6 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0808.permutations
    pair_query0407.permutations (row_hnum_of_cached_queries integerGrams directData pair0808 pair0407 808 407 46 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0808
    pair_query0407 holo_map046 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 26 28 196 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    26 6 28 234 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0897 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 26 13 234 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1882 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    26 6 13 196 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1902 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0358 (by decide +kernel) )) scalar056_02)

theorem coefficient_0808_0466 :
    rowColumnCheck integerGrams directData pair0808 466 = true :=
  row_decoded_column integerGrams directData pair0808 pair0466 466 pair_query0466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0466 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808
    pair0466 13 28 7 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0808.permutations pair_query0466.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0808 pair0466 808 466 46 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0808 pair_query0466 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 25 28 204 2 26 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0878 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 25 7 28 226 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0896 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 25 13 226 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1883 ordered_query1688
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 7 13 204 2 12 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) )) scalar056_06)

theorem coefficient_0808_0587 :
    rowColumnCheck integerGrams directData pair0808 587 = true :=
  row_decoded_column integerGrams directData pair0808 pair0587 587 pair_query0587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0587 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808
    pair0587 13 28 9 29 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0808.permutations pair_query0587.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0808 pair0587 808 587 46 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0808 pair_query0587 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 29 28 4 1 31 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0880 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 9 28 42 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0900 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 29 13 42 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1885 ordered_query1956 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 9 13 4 1 25 21 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021 (by decide +kernel) )) scalar036_01)

theorem coefficient_0808_0808 :
    rowColumnCheck integerGrams directData pair0808 808 = true :=
  row_decoded_column integerGrams directData pair0808 pair0808 808 pair_query0808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair0808 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808
    pair0808 13 28 13 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0808.permutations pair_query0808.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0808 pair0808 808 808 46 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0808 pair_query0808 holo_map046 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 28 28 0 0 13 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0899 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 28 13 28 46 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0899 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 28 13 46 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1889 ordered_query1889
    mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 13 13 0 0 28 13 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1889 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0808_1020 :
    rowColumnCheck integerGrams directData pair0808 1020 = true :=
  row_decoded_column integerGrams directData pair0808 pair1020 1020 pair_query1020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair1020 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0808
    pair1020 13 28 17 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0808.permutations pair_query1020.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0808 pair1020 808 1020 46 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0808 pair_query1020 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 34 28 66 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0888 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 17 28 108 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0905 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 34 13 108 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1893 ordered_query2291
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 17 13 66 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1910 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0808_1161 :
    rowColumnCheck integerGrams directData pair0808 1161 = true :=
  row_decoded_column integerGrams directData pair0808 pair1161 1161 pair_query1161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair1161 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0808 pair1161 13 28 20 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0808.permutations
    pair_query1161.permutations (row_hnum_of_cached_queries integerGrams directData pair0808 pair1161 808 1161 46 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0808
    pair_query1161 holo_map046 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 31 28 78 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0891 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    31 20 28 96 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0902 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 31 13 96 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 31 20 13 78 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1907 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0809_0024 :
    rowColumnCheck integerGrams directData pair0809 24 = true :=
  row_decoded_column integerGrams directData pair0809 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0024 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0809 pair0024 13 29 0 24 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0809.permutations
    pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair0024 809 24 42 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 24 29 72 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    24 0 29 98 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0895 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 24 13 98 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1943
    ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 0 13 72 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1967 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0809_0089 :
    rowColumnCheck integerGrams directData pair0809 89 = true :=
  row_decoded_column integerGrams directData pair0809 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0089 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0809 pair0089 13 29 1 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0809.permutations
    pair_query0089.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair0089 809 89 42 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query0089 holo_map042 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 23 29 64 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0872 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    23 1 29 106 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0894 ordered_query0096 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 23 13 106 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1944
    ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 1 13 64 1 15 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0601
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0809_0157 :
    rowColumnCheck integerGrams directData pair0809 157 = true :=
  row_decoded_column integerGrams directData pair0809 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0809 pair0157 13 29 2 26 0 0 0 0 0 pair_query0809.permutations pair_query0157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0809 pair0157 809 157 42 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0157 holo_map042 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 26
    29 192 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 26 2 29 234 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0897 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 26 13 234 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 2 13 192 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0809_0220 :
    rowColumnCheck integerGrams directData pair0809 220 = true :=
  row_decoded_column integerGrams directData pair0809 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0809 pair0220 13 29 3 25 0 0 0 0 0 pair_query0809.permutations pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0809 pair0220 809 220 42 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 25
    29 200 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 25 3 29 226 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0896 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 25 13 226 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 3 13 200 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_0809_0347 :
    rowColumnCheck integerGrams directData pair0809 347 = true :=
  row_decoded_column integerGrams directData pair0809 pair0347 347 pair_query0347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0347 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0809 pair0347 13 29 5 27 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0809.permutations
    pair_query0347.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair0347 809 347 42 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query0347 holo_map042 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 27 29 68 1 31 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0876 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 27 5 29 110 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0898 ordered_query0364 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 27 13 110 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1948 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 29 27 5 13 68 1 35 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1970 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421 (by decide +kernel) )) scalar063_00)

theorem coefficient_0809_0586 :
    rowColumnCheck integerGrams directData pair0809 586 = true :=
  row_decoded_column integerGrams directData pair0809 pair0586 586 pair_query0586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0586 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0809 pair0586 13 29 9 28 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0809.permutations
    pair_query0586.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair0586 809 586 42 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query0586 holo_map042 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 28 29 4 1 31 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0880 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    28 9 29 46 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0899 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 28 13 46 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1952
    ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 9 13 4 1 35 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1971 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0809_0809 :
    rowColumnCheck integerGrams directData pair0809 809 = true :=
  row_decoded_column integerGrams directData pair0809 pair0809 809 pair_query0809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0809 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0809
    pair0809 13 29 13 29 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0809.permutations pair_query0809.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0809 pair0809 809 809 42 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0809 holo_map042 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 29 29 0 0 13 29 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0900 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 13 29 42 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0900 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 29 13 42 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1956 ordered_query1956
    mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 13 13 0 0 29 13 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1956 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0809_0967 :
    rowColumnCheck integerGrams directData pair0809 967 = true :=
  row_decoded_column integerGrams directData pair0809 pair0967 967 pair_query0967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0967 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0809 pair0967 13 29 16 31 0 0 0 0 0 pair_query0809.permutations pair_query0967.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0809 pair0967 809 967 42 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0967 holo_map042 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 31 29 74 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 31 16 29 96 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 31 13 96 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1959 ordered_query2090
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 16 13 74 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1974 ordered_query1085 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0809_1016 :
    rowColumnCheck integerGrams directData pair0809 1016 = true :=
  row_decoded_column integerGrams directData pair0809 pair1016 1016 pair_query1016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0809 pair1016 13 29 17 30 0 0 0 0 0 pair_query0809.permutations pair_query1016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0809 pair1016 809 1016 42 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0809 pair_query1016 holo_map042 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 30 29 66 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 30 17 29 104 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 30 13 104 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1960 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 17 13 66 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query1152 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0809_1068 :
    rowColumnCheck integerGrams directData pair0809 1068 = true :=
  row_decoded_column integerGrams directData pair0809 pair1068 1068 pair_query1068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1068 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0809
    pair1068 13 29 18 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0809.permutations pair_query1068.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0809 pair1068 809 1068 42 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0809 pair_query1068 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 33 29 194 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0889 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33 18 29 232 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0904 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 33 13 232 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1961 ordered_query2224
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 18 13 194 3 15 9 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1976 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0809_1115 :
    rowColumnCheck integerGrams directData pair0809 1115 = true :=
  row_decoded_column integerGrams directData pair0809 pair1115 1115 pair_query1115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1115 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0809 pair1115 13 29 19 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0809.permutations
    pair_query1115.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair1115 809 1115 42 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query1115 holo_map042 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 32 29 202 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0890 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    32 19 29 224 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0903 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 32 13 224 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1962 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    32 19 13 202 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1975 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0809_1850 :
    rowColumnCheck integerGrams directData pair0809 1850 = true :=
  row_decoded_column integerGrams directData pair0809 pair1850 1850 pair_query1850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1850 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0809 pair1850 13 29 38 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0809.permutations
    pair_query1850.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair1850 809 1850 42 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query1850 holo_map042 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 45 29 65 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0909 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    45 38 29 107 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0916 ordered_query2575 mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 38 45 13 107 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1981
    ordered_query3028 mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 38 13 65 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1988 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0809_2095 :
    rowColumnCheck integerGrams directData pair0809 2095 = true :=
  row_decoded_column integerGrams directData pair0809 pair2095 2095 pair_query2095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair2095 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0809 pair2095 13 29 48 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0809.permutations
    pair_query2095.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair2095 809 2095 42 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query2095 holo_map042 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 55 29 81 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0919 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    55 48 29 123 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0926 ordered_query3245 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 48 55 13 123 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1991
    ordered_query3698 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 48 13 81 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1998 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0809_2240 :
    rowColumnCheck integerGrams directData pair0809 2240 = true :=
  row_decoded_column integerGrams directData pair0809 pair2240 2240 pair_query2240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair2240 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0809 pair2240 13 29 58 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0809.permutations
    pair_query2240.permutations (row_hnum_of_cached_queries integerGrams directData pair0809 pair2240 809 2240 42 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0809
    pair_query2240 holo_map042 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 65 29 80 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0929 ordered_query4384 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 65 58 29 122 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0936 ordered_query3915 mixed_map122 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 58 65 13 122 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2001 ordered_query4368 mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    65 58 13 80 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2008 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0810_0102 :
    rowColumnCheck integerGrams directData pair0810 102 = true :=
  row_decoded_column integerGrams directData pair0810 pair0102 102 pair_query0102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0102 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810
    pair0102 13 30 1 36 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0810.permutations pair_query0102.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0810 pair0102 810 102 104 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0102 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 36 30 64 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0872 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 1 30 40 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0907 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 36 13 40 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2011
    ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 1 13 64 1 6 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0241
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0810_0355 :
    rowColumnCheck integerGrams directData pair0810 355 = true :=
  row_decoded_column integerGrams directData pair0810 pair0355 355 pair_query0355.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0355 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810 pair0355 13 30 5 35 0 0 0 0 0 pair_query0810.permutations pair_query0355.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0810 pair0355 810 355 104 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0355 holo_map104 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5
    35 30 68 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 35 5 30 44 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0906 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 35 13 44 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 5 13 68 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )) scalar065_10)

theorem coefficient_0810_0592 :
    rowColumnCheck integerGrams directData pair0810 592 = true :=
  row_decoded_column integerGrams directData pair0810 pair0592 592 pair_query0592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0592 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810 pair0592 13 30 9 34 0 0 0 0 0 pair_query0810.permutations pair_query0592.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0810 pair0592 810 592 104 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0592 holo_map104 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    34 30 4 1 31 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 34 9 30 108 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0905 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0110
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 34 13 108 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 9 13 4 1 6 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )) scalar065_10)

theorem coefficient_0810_0757 :
    rowColumnCheck integerGrams directData pair0810 757 = true :=
  row_decoded_column integerGrams directData pair0810 pair0757 757 pair_query0757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0757 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810
    pair0757 13 30 12 31 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0810.permutations pair_query0757.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0810 pair0757 810 757 104 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0757 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 31 30 8 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0883 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 12 30 96 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0902 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 31 13 96 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2022
    ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 12 13 8 1 6 3 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0243
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0810_0810 :
    rowColumnCheck integerGrams directData pair0810 810 = true :=
  row_decoded_column integerGrams directData pair0810 pair0810 810 pair_query0810.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0810 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0810 pair0810 13 30 13 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0810.permutations
    pair_query0810.permutations (row_hnum_of_cached_queries integerGrams directData pair0810 pair0810 810 810 104 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0810
    pair_query0810 holo_map104 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 30 30 0 0 13 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0884 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0901 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 30 13 30 104 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0901 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 13 30 13 104 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2023 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 13 13 0 0 30 13 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2023 (by decide +kernel) )) scalar036_03)

theorem coefficient_0810_0866 :
    rowColumnCheck integerGrams directData pair0810 866 = true :=
  row_decoded_column integerGrams directData pair0810 pair0866 866 pair_query0866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0866 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810 pair0866 13 30 14 33 0 0 0 0 0 pair_query0810.permutations pair_query0866.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0810 pair0866 810 866 104 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0866 holo_map104 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14
    33 30 128 1 33 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 33 14 30 232 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0904 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 33 13 232 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 14 13 128 1 6 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0810_0917 :
    rowColumnCheck integerGrams directData pair0810 917 = true :=
  row_decoded_column integerGrams directData pair0810 pair0917 917 pair_query0917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0917 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810 pair0917 13 30 15 32 0 0 0 0 0 pair_query0810.permutations pair_query0917.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0810 pair0917 810 917 104 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0917 holo_map104 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15
    32 30 136 1 23 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 32 15 30 224 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0903 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 32 13 224 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 15 13 136 1 6 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )) scalar065_10)

theorem coefficient_0810_1015 :
    rowColumnCheck integerGrams directData pair0810 1015 = true :=
  row_decoded_column integerGrams directData pair0810 pair1015 1015 pair_query1015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair1015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810 pair1015 13 30 17 29 0 0 0 0 0 pair_query0810.permutations pair_query1015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0810 pair1015 810 1015 104 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0810 pair_query1015 holo_map104 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    17 29 30 66 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0888 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 29 17 30 42 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 29 13 42 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 17 13 66 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query1152 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0810_1245 :
    rowColumnCheck integerGrams directData pair0810 1245 = true :=
  row_decoded_column integerGrams directData pair0810 pair1245 1245 pair_query1245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair1245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0810 pair1245 13 30 22 24 0 0 0 0 0 pair_query0810.permutations pair_query1245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0810 pair1245 810 1245 104 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0810 pair_query1245 holo_map104 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    22 24 30 10 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 24 22 30 98 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0895 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 24 13 98 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 24 22 13 10 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query1487 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0811_0036 :
    rowColumnCheck integerGrams directData pair0811 36 = true :=
  row_decoded_column integerGrams directData pair0811 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0036 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0811 pair0036 13 31 0 36 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0811.permutations
    pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair0036 811 36 96 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 36 31 72 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    36 0 31 40 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0907 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 36 13 40 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 36 0 13 72 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2113 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

theorem coefficient_0811_0293 :
    rowColumnCheck integerGrams directData pair0811 293 = true :=
  row_decoded_column integerGrams directData pair0811 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0811 pair0293 13 31 4 35 0 0 0 0 0 pair_query0811.permutations pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0811 pair0293 811 293 96 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0811 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4
    35 31 76 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 35 4 31 44 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0906 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 35 13 44 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2081 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 4 13 76 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2112 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0811_0534 :
    rowColumnCheck integerGrams directData pair0811 534 = true :=
  row_decoded_column integerGrams directData pair0811 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0811 pair0534 13 31 8 34 0 0 0 0 0 pair_query0811.permutations pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0811 pair0534 811 534 96 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0811 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    34 31 12 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 34 8 31 108 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0905 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 34 13 108 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2085 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 8 13 12 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2111 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0811_0756 :
    rowColumnCheck integerGrams directData pair0811 756 = true :=
  row_decoded_column integerGrams directData pair0811 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0756 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0811 pair0756 13 31 12 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0811.permutations
    pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair0756 811 756 96 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 30 31 8 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0883 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    30 12 31 104 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0901 ordered_query0835 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 12 30 13 104 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2089
    ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 12 13 8 1 16 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0643
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0811_0811 :
    rowColumnCheck integerGrams directData pair0811 811 = true :=
  row_decoded_column integerGrams directData pair0811 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0811 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0811
    pair0811 13 31 13 31 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0811.permutations pair_query0811.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0811 pair0811 811 811 96 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0811 pair_query0811 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 31 31 0 0 13 31 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0902 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 13 31 96 2 2 2 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0902 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 31 13 96 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2090
    ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 13 13 0 0 31 13 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2090 (by decide +kernel) )) scalar063_06)

theorem coefficient_0811_0865 :
    rowColumnCheck integerGrams directData pair0811 865 = true :=
  row_decoded_column integerGrams directData pair0811 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0865 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0811 pair0865 13 31 14 32 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0811.permutations
    pair_query0865.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair0865 811 865 96 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query0865 holo_map096 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 32 31 128 1 33 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0885 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 32 14 31 224 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0903 ordered_query0969 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 32 13 224 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2091 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 32 14 13 128 1 36 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2109 ordered_query0951 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463 (by decide +kernel) )) scalar063_00)

theorem coefficient_0811_0918 :
    rowColumnCheck integerGrams directData pair0811 918 = true :=
  row_decoded_column integerGrams directData pair0811 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0918 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0811 pair0918 13 31 15 33 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0811.permutations
    pair_query0918.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair0918 811 918 96 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query0918 holo_map096 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 33 31 136 1 23 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0886 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 33 15 31 232 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0904 ordered_query1036 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 33 13 232 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2092 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 33 15 13 136 1 26 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2110 ordered_query1018 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1073 (by decide +kernel) )) scalar063_00)

theorem coefficient_0811_0965 :
    rowColumnCheck integerGrams directData pair0811 965 = true :=
  row_decoded_column integerGrams directData pair0811 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair0965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0811 pair0965 13 31 16 29 0 0 0 0 0 pair_query0811.permutations pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0811 pair0965 811 965 96 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0811 pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    16 29 31 74 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0887 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 29 16 31 42 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0900 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 29 13 42 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 16 13 74 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2106 ordered_query1085 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0811_1158 :
    rowColumnCheck integerGrams directData pair0811 1158 = true :=
  row_decoded_column integerGrams directData pair0811 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair1158 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0811 pair1158 13 31 20 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0811.permutations
    pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair1158 811 1158 96 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 28 31 78 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0891 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    28 20 31 46 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0899 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 28 13 46 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2097
    ordered_query1889 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 20 13 78 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2105 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0811_1203 :
    rowColumnCheck integerGrams directData pair0811 1203 = true :=
  row_decoded_column integerGrams directData pair0811 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair1203 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0811
    pair1203 13 31 21 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0811.permutations pair_query1203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0811 pair1203 811 1203 96 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0811 pair_query1203 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 21 27 31 14 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0892
    ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 21 31 110 3 6 15 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0898 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 27 13 110 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2098 ordered_query1822
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 21 13 14 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2104 ordered_query1420 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_0811_1244 :
    rowColumnCheck integerGrams directData pair0811 1244 = true :=
  row_decoded_column integerGrams directData pair0811 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair1244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0811 pair1244 13 31 22 23 0 0 0 0 0 pair_query0811.permutations pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0811 pair1244 811 1244 96 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0811 pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    22 23 31 10 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0893 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 23 22 31 106 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0894 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 23 13 106 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2099 ordered_query1554 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 22 13 10 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2100 ordered_query1487 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0811_1981 :
    rowColumnCheck integerGrams directData pair0811 1981 = true :=
  row_decoded_column integerGrams directData pair0811 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair1981 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0811 pair1981 13 31 43 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0811.permutations
    pair_query1981.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair1981 811 1981 96 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query1981 holo_map096 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 46 31 9 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0914 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    46 43 31 105 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0917 ordered_query2912 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 43 46 13 105 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2120
    ordered_query3095 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46 43 13 9 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2123 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0811_2176 :
    rowColumnCheck integerGrams directData pair0811 2176 = true :=
  row_decoded_column integerGrams directData pair0811 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair2176 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0811 pair2176 13 31 53 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0811.permutations
    pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair2176 811 2176 96 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 56 31 25 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0924 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    56 53 31 121 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0927 ordered_query3582 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 53 56 13 121 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2130
    ordered_query3765 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56 53 13 25 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2133 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0811_2271 :
    rowColumnCheck integerGrams directData pair0811 2271 = true :=
  row_decoded_column integerGrams directData pair0811 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0811 pair2271 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0811 pair2271 13 31 63 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0811.permutations
    pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData pair0811 pair2271 811 2271 96 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0811
    pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 66 31 24 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0934 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 66 63 31 120 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0937 ordered_query4252 First066Data.first066_mixed_map120
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 63 66 13 120 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2140 ordered_query4435 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 66 63 13 24 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2143 ordered_query4234
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0812_0231 :
    rowColumnCheck integerGrams directData pair0812 231 = true :=
  row_decoded_column integerGrams directData pair0812 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812 pair0231 13 32 3 36 0 0 0 0 0 pair_query0812.permutations pair_query0231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0812 pair0231 812 231 224 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0812 pair_query0231 holo_map224 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3
    36 32 200 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 3 32 40 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query0233 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 3 36 13 40 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2147 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 3 13 200 2 4 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2180 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0812_0476 :
    rowColumnCheck integerGrams directData pair0812 476 = true :=
  row_decoded_column integerGrams directData pair0812 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0476 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812
    pair0476 13 32 7 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0812.permutations pair_query0476.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0812 pair0476 812 476 224 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0812 pair_query0476
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 35 32 204 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0878 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    35 7 32 44 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0906 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 35 13 44 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2151
    ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 7 13 204 2 4 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0812_0705 :
    rowColumnCheck integerGrams directData pair0812 705 = true :=
  row_decoded_column integerGrams directData pair0812 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0705 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0812 pair0705 13 32 11 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0812.permutations
    pair_query0705.permutations (row_hnum_of_cached_queries integerGrams directData pair0812 pair0705 812 705 224 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0812
    pair_query0705 holo_map224 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 34 32 140 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    34 11 32 108 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0905 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 34 13 108 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2155
    ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 11 13 140 2 4 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2178 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0812_0759 :
    rowColumnCheck integerGrams directData pair0812 759 = true :=
  row_decoded_column integerGrams directData pair0812 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812 pair0759 13 32 12 33 0 0 0 0 0 pair_query0812.permutations pair_query0759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0812 pair0759 812 759 224 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0812 pair_query0759 holo_map224 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 33 32 8 1 13 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 33 12 32 232 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0904 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 33 13 232 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 12 13 8 1 26 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) )) scalar065_10)

theorem coefficient_0812_0812 :
    rowColumnCheck integerGrams directData pair0812 812 = true :=
  row_decoded_column integerGrams directData pair0812 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0812 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812
    pair0812 13 32 13 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0812.permutations pair_query0812.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0812 pair0812 812 812 224 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0812 pair_query0812 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 32 32 0 0 13 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0903 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 32
    13 32 224 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0903 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 32 13 224 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2157
    ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 13 13 0 0 32 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2157 (by decide +kernel) )) scalar056_13)

theorem coefficient_0812_0864 :
    rowColumnCheck integerGrams directData pair0812 864 = true :=
  row_decoded_column integerGrams directData pair0812 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0864 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812
    pair0864 13 32 14 31 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0812.permutations pair_query0864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0812 pair0864 812 864 224 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0812 pair_query0864
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 31 32 128 1 33 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0885 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    31 14 32 96 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0902 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 31 13 96 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2158 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 31 14 13 128 1 26 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1063 (by decide +kernel) )) scalar036_01)

theorem coefficient_0812_0915 :
    rowColumnCheck integerGrams directData pair0812 915 = true :=
  row_decoded_column integerGrams directData pair0812 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair0915 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812 pair0915 13 32 15 30 0 0 0 0 0 pair_query0812.permutations pair_query0915.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0812 pair0915 812 915 224 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0812 pair_query0915 holo_map224 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 30 32 136 1 23 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 30 15 32 104 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 30 13 104 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2159 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 15 13 136 1 16 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0812_1112 :
    rowColumnCheck integerGrams directData pair0812 1112 = true :=
  row_decoded_column integerGrams directData pair0812 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair1112 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0812 pair1112 13 32 19 29 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0812.permutations
    pair_query1112.permutations (row_hnum_of_cached_queries integerGrams directData pair0812 pair1112 812 1112 224 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0812
    pair_query1112 holo_map224 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 29 32 202 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0890 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    29 19 32 42 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0900 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 29 13 42 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2163
    ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 19 13 202 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2173 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0812_1247 :
    rowColumnCheck integerGrams directData pair0812 1247 = true :=
  row_decoded_column integerGrams directData pair0812 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0812 pair1247 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0812
    pair1247 13 32 22 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0812.permutations pair_query1247.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0812 pair1247 812 1247 224 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0812 pair_query1247
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 26 32 10 2 4 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0893 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 22 32 234 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0897 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 26 13 234 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2166 ordered_query1755
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 22 13 10 2 26 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2170 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) )) scalar056_06)

theorem coefficient_0813_0167 :
    rowColumnCheck integerGrams directData pair0813 167 = true :=
  row_decoded_column integerGrams directData pair0813 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813 pair0167 13 33 2 36 0 0 0 0 0 pair_query0813.permutations pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0813 pair0167 813 167 232 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0813 pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2
    36 33 192 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 36 2 33 40 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0907 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 36 13 40 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2213 ordered_query2425
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 2 13 192 2 4 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2247 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0813_0416 :
    rowColumnCheck integerGrams directData pair0813 416 = true :=
  row_decoded_column integerGrams directData pair0813 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0416 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0813 pair0416 13 33 6 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0813.permutations
    pair_query0416.permutations (row_hnum_of_cached_queries integerGrams directData pair0813 pair0416 813 416 232 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0813
    pair_query0416 holo_map232 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 35 33 196 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    35 6 33 44 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0906 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 35 13 44 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2217
    ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 6 13 196 2 4 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2246 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0813_0649 :
    rowColumnCheck integerGrams directData pair0813 649 = true :=
  row_decoded_column integerGrams directData pair0813 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0649 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813
    pair0649 13 33 10 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0813.permutations pair_query0649.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0813 pair0649 813 649 232 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0813 pair_query0649
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 34 33 132 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    34 10 33 108 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0905 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 34 13 108 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2221
    ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 10 13 132 2 4 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2245 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0813_0758 :
    rowColumnCheck integerGrams directData pair0813 758 = true :=
  row_decoded_column integerGrams directData pair0813 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813 pair0758 13 33 12 32 0 0 0 0 0 pair_query0813.permutations pair_query0758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0813 pair0758 813 758 232 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0813 pair_query0758 holo_map232 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 32 33 8 1 13 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 32 12 33 224 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0903 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 32 13 224 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2223 ordered_query2157 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 12 13 8 1 36 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2243 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1443 (by decide +kernel) )) scalar065_10)

theorem coefficient_0813_0813 :
    rowColumnCheck integerGrams directData pair0813 813 = true :=
  row_decoded_column integerGrams directData pair0813 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0813 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813
    pair0813 13 33 13 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0813.permutations pair_query0813.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0813 pair0813 813 813 232 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0813 pair_query0813 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 33 33 0 0 13 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33
    13 33 232 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0904 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 33 13 232 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2224
    ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 13 13 0 0 33 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2224 (by decide +kernel) )) scalar056_13)

theorem coefficient_0813_0863 :
    rowColumnCheck integerGrams directData pair0813 863 = true :=
  row_decoded_column integerGrams directData pair0813 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813 pair0863 13 33 14 30 0 0 0 0 0 pair_query0813.permutations pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0813 pair0863 813 863 232 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0813 pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    14 30 33 128 1 33 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 30 14 33 104 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0901 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 30 13 104 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2225 ordered_query2023 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 14 13 128 1 16 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0813_0916 :
    rowColumnCheck integerGrams directData pair0813 916 = true :=
  row_decoded_column integerGrams directData pair0813 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair0916 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813
    pair0916 13 33 15 31 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0813.permutations pair_query0916.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0813 pair0916 813 916 232 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0813 pair_query0916
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 31 33 136 1 23 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0886 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0946 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    31 15 33 96 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0902 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 31 13 96 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2226 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 31 15 13 136 1 36 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2242 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1473 (by decide +kernel) )) scalar036_01)

theorem coefficient_0813_1064 :
    rowColumnCheck integerGrams directData pair0813 1064 = true :=
  row_decoded_column integerGrams directData pair0813 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair1064 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0813
    pair1064 13 33 18 29 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0813.permutations pair_query1064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0813 pair1064 813 1064 232 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0813 pair_query1064
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 18 29 33 194 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0889 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    29 18 33 42 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0900 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 29 13 42 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2229
    ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 18 13 194 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2240 ordered_query1219 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0813_1246 :
    rowColumnCheck integerGrams directData pair0813 1246 = true :=
  row_decoded_column integerGrams directData pair0813 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0813 pair1246 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0813 pair1246 13 33 22 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0813.permutations
    pair_query1246.permutations (row_hnum_of_cached_queries integerGrams directData pair0813 pair1246 813 1246 232 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0813
    pair_query1246 holo_map232 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 25 33 10 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0893 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    25 22 33 226 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0896 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 25 13 226 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2233 ordered_query1688 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    25 22 13 10 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2236 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0769 (by decide +kernel) )) scalar056_02)

theorem coefficient_0814_0101 :
    rowColumnCheck integerGrams directData pair0814 101 = true :=
  row_decoded_column integerGrams directData pair0814 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0814 pair0101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0814 pair0101 13 34 1 35 0 0 0 0 0 pair_query0814.permutations pair_query0101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0814 pair0101 814 101 108 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0814 pair_query0101 holo_map108 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1
    35 34 64 1 11 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0466 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 35 1 34 44 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0906 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 35 13 44 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2279 ordered_query2358 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 1 13 64 1 36 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1441 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
