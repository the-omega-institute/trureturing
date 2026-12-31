/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch008.coefficient_0675_0558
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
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

theorem coefficient_0675_0558 :
    rowColumnCheck integerGrams directData pair0675 558 = true :=
  row_decoded_column integerGrams directData pair0675 pair0558 558 pair_query0558.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0558 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675 pair0558 10 60 8 58 0 0 0 0 0 pair_query0675.permutations pair_query0558.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0675 pair0558 675 558 92 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0558 holo_map092 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 58
    60 136 1 12 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 58 8 60 212 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0728 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 8 58 10 212 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4028 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 8 10 136 1 39 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4078 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1562 (by decide +kernel) )) scalar065_10)

theorem coefficient_0675_0615 :
    rowColumnCheck integerGrams directData pair0675 615 = true :=
  row_decoded_column integerGrams directData pair0675 pair0615 615 pair_query0615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0615 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675 pair0615 10 60 9 57 0 0 0 0 0 pair_query0675.permutations pair_query0615.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0675 pair0615 675 615 92 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0615 holo_map092 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 57
    60 128 1 22 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0889 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 9 60 220 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query0663 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 9 57 10 220 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4029 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 9 10 128 1 19 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4077 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0792 (by decide +kernel) )) scalar065_10)

theorem coefficient_0675_0675 :
    rowColumnCheck integerGrams directData pair0675 675 = true :=
  row_decoded_column integerGrams directData pair0675 pair0675 675 pair_query0675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0675 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675
    pair0675 10 60 10 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0675.permutations pair_query0675.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0675 pair0675 675 675 92 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0675 holo_map092 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 60 60 0 0 10 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 60 10 60 92 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0730 ordered_query0730 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 10 60 10 92 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4030 ordered_query4030
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 10 10 0 0 60 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4030 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0675_0730 :
    rowColumnCheck integerGrams directData pair0675 730 = true :=
  row_decoded_column integerGrams directData pair0675 pair0730 730 pair_query0730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0730 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675
    pair0730 10 60 11 59 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0675.permutations pair_query0730.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0675 pair0730 675 730 92 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0730 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 59 60 8 1 22 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0681 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 11 60 84 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0729 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 59 10 84 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4031
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 11 10 8 1 39 32 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1592
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0675_0841 :
    rowColumnCheck integerGrams directData pair0675 841 = true :=
  row_decoded_column integerGrams directData pair0675 pair0841 841 pair_query0841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0841 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675
    pair0841 10 60 13 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0675.permutations pair_query0841.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0675 pair0841 675 841 92 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0841 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 61 60 132 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0683 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61 13 60 216 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0731 ordered_query0931 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 61 10 216 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4033 ordered_query4097
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 13 10 132 2 7 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4081 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) )) scalar056_06)

theorem coefficient_0675_1857 :
    rowColumnCheck integerGrams directData pair0675 1857 = true :=
  row_decoded_column integerGrams directData pair0675 pair1857 1857 pair_query1857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair1857 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0675 pair1857 10 60 38 52 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0675.permutations
    pair_query1857.permutations (row_hnum_of_cached_queries integerGrams directData pair0675 pair1857 675 1857 92 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0675
    pair_query1857 holo_map092 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 52 60 197 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0708 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    52 38 60 153 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0722 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 52 10 153 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4058
    ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 38 10 197 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4072 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0675_1959 :
    rowColumnCheck integerGrams directData pair0675 1959 = true :=
  row_decoded_column integerGrams directData pair0675 pair1959 1959 pair_query1959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair1959 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675
    pair1959 10 60 42 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0675.permutations pair_query1959.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0675 pair1959 675 1959 92 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0675 pair_query1959 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 48 60 137 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0712 ordered_query3276 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 42 60 213 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0718 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 48 10 213 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4062 ordered_query3226
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 48 42 10 137 2 27 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4068 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0676_0194 :
    rowColumnCheck integerGrams directData pair0676 194 = true :=
  row_decoded_column integerGrams directData pair0676 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676 pair0194 10 61 2 63 0 0 0 0 0 pair_query0676.permutations pair_query0194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0676 pair0194 676 194 216 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0194 holo_map216 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    63 61 68 1 12 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 63 2 61 156 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0733 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 63 10 156 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4089 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 2 10 68 1 29 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4150 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1162 (by decide +kernel) )) scalar065_10)

theorem coefficient_0676_0443 :
    rowColumnCheck integerGrams directData pair0676 443 = true :=
  row_decoded_column integerGrams directData pair0676 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0443 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676
    pair0443 10 61 6 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0676.permutations pair_query0443.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0676 pair0443 676 443 216 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0443
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 62 61 64 1 22 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0676 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    62 6 61 152 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0732 ordered_query0463 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 6 62 10 152 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4093 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 62 6 10 64 1 39 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4149 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1592 (by decide +kernel) )) scalar036_01)

theorem coefficient_0676_0676 :
    rowColumnCheck integerGrams directData pair0676 676 = true :=
  row_decoded_column integerGrams directData pair0676 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0676 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676
    pair0676 10 61 10 61 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0676.permutations pair_query0676.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0676 pair0676 676 676 216 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0676 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 61 61 0 0 10 61 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61
    10 61 216 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0731 ordered_query0731 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 10 61 10 216 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4097
    ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 61 10 10 0 0 61 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4148 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4097 (by decide +kernel) )) scalar056_13)

theorem coefficient_0676_0785 :
    rowColumnCheck integerGrams directData pair0676 785 = true :=
  row_decoded_column integerGrams directData pair0676 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0785 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676 pair0785 10 61 12 59 0 0 0 0 0 pair_query0676.permutations pair_query0785.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0676 pair0785 676 785 216 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0785 holo_map216 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 59 61 140 2 21 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 12 61 84 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 59 10 84 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4099 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 12 10 140 2 16 24 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4146 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0676_0840 :
    rowColumnCheck integerGrams directData pair0676 840 = true :=
  row_decoded_column integerGrams directData pair0676 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0840 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676
    pair0840 10 61 13 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0676.permutations pair_query0840.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0676 pair0840 676 840 216 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0840
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 60 61 132 2 22 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0683 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    60 13 61 92 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0730 ordered_query0932 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 13 60 10 92 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4100
    ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 13 10 132 2 16 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4147 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0475
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0676_0890 :
    rowColumnCheck integerGrams directData pair0676 890 = true :=
  row_decoded_column integerGrams directData pair0676 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676 pair0890 10 61 14 57 0 0 0 0 0 pair_query0676.permutations pair_query0890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0676 pair0890 676 890 216 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0890 holo_map216 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 57 61 4 1 22 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0889 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 14 61 220 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query0999 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 14 57 10 220 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4101 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 14 10 4 1 19 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4144 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0792 (by decide +kernel) )) scalar065_10)

theorem coefficient_0676_0943 :
    rowColumnCheck integerGrams directData pair0676 943 = true :=
  row_decoded_column integerGrams directData pair0676 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0943 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0676 pair0943 10 61 15 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0676.permutations
    pair_query0943.permutations (row_hnum_of_cached_queries integerGrams directData pair0676 pair0943 676 943 216 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0676
    pair_query0943 holo_map216 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 58 61 12 2 22 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    58 15 61 212 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0728 ordered_query1066 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 15 58 10 212 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4102 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    58 15 10 12 2 16 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4145 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0475 (by decide +kernel) )) scalar056_02)

theorem coefficient_0676_1886 :
    rowColumnCheck integerGrams directData pair0676 1886 = true :=
  row_decoded_column integerGrams directData pair0676 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair1886 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0676 pair1886 10 61 39 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0676.permutations
    pair_query1886.permutations (row_hnum_of_cached_queries integerGrams directData pair0676 pair1886 676 1886 216 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0676
    pair_query1886 holo_map216 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 53 61 69 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0709 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    53 39 61 157 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0723 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 53 10 157 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4126
    ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 39 10 69 2 26 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4140 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0676_1984 :
    rowColumnCheck integerGrams directData pair0676 1984 = true :=
  row_decoded_column integerGrams directData pair0676 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair1984 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0676
    pair1984 10 61 43 49 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0676.permutations pair_query1984.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0676 pair1984 676 1984 216 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0676 pair_query1984
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 49 61 141 3 5 14 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0713 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    49 43 61 85 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0719 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 49 10 85 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4130
    ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 43 10 141 3 17 13 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4136 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0677_0059 :
    rowColumnCheck integerGrams directData pair0677 59 = true :=
  row_decoded_column integerGrams directData pair0677 pair0059 59 pair_query0059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0059 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0677 pair0059 10 62 0 59 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0677.permutations
    pair_query0059.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair0059 677 59 152 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query0059 holo_map152 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 59 62 204 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    59 0 62 84 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0729 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 59 10 84 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4154 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 59 0 10 204 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4213 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_0677_0126 :
    rowColumnCheck integerGrams directData pair0677 126 = true :=
  row_decoded_column integerGrams directData pair0677 pair0126 126 pair_query0126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0126 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0677 pair0126 10 62 1 60 0 0 0 0 0 pair_query0677.permutations pair_query0126.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0677 pair0126 677 126 152 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0677 pair_query0126 holo_map152 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    1 60 62 196 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 60 1 62 92 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0730 ordered_query0129 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 1 60 10 92 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4155 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 1 10 196 2 16 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4214 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_0677_0188 :
    rowColumnCheck integerGrams directData pair0677 188 = true :=
  row_decoded_column integerGrams directData pair0677 pair0188 188 pair_query0188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0188 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0677 pair0188 10 62 2 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0677.permutations
    pair_query0188.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair0188 677 188 152 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query0188 holo_map152 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 57 62 68 1 12 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    57 2 62 220 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0727 ordered_query0196 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 2 57 10 220 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4156
    ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 2 10 68 1 19 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4211 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0762
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0677_0253 :
    rowColumnCheck integerGrams directData pair0677 253 = true :=
  row_decoded_column integerGrams directData pair0677 pair0253 253 pair_query0253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0677 pair0253 10 62 3 58 0 0 0 0 0 pair_query0677.permutations pair_query0253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0677 pair0253 677 253 152 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0677 pair_query0253 holo_map152 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    3 58 62 76 2 18 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 58 3 62 212 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0728 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 58 10 212 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4157 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 3 10 76 2 16 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4212 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_0677_0442 :
    rowColumnCheck integerGrams directData pair0677 442 = true :=
  row_decoded_column integerGrams directData pair0677 pair0442 442 pair_query0442.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0442 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0677 pair0442 10 62 6 61 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0677.permutations
    pair_query0442.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair0442 677 442 152 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query0442 holo_map152 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 61 62 64 1 22 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0676 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0919 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 6 62 216 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0731 ordered_query0464 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 61 10 216 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4160 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 61 6 10 64 1 29 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4215 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1192 (by decide +kernel) )) scalar063_00)

theorem coefficient_0677_0677 :
    rowColumnCheck integerGrams directData pair0677 677 = true :=
  row_decoded_column integerGrams directData pair0677 pair0677 677 pair_query0677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0677 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0677
    pair0677 10 62 10 62 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0677.permutations pair_query0677.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0677 pair0677 677 677 152 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0677 pair_query0677 holo_map152
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 62 62 0 0 10 62 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62
    10 62 152 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0732 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 62 10 152 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4164 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 10 10 0 0 62 10 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4216 ordered_query0680 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4164 (by decide +kernel) )) scalar063_06)

theorem coefficient_0677_0896 :
    rowColumnCheck integerGrams directData pair0677 896 = true :=
  row_decoded_column integerGrams directData pair0677 pair0896 896 pair_query0896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair0896 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0677 pair0896 10 62 14 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0677.permutations
    pair_query0896.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair0896 677 896 152 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query0896 holo_map152 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 63 62 4 1 22 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0684 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0919 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    63 14 62 156 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0733 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 63 10 156 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4168
    ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 14 10 4 1 29 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4217 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1192
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0677_1099 :
    rowColumnCheck integerGrams directData pair0677 1099 = true :=
  row_decoded_column integerGrams directData pair0677 pair1099 1099 pair_query1099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1099 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0677 pair1099 10 62 18 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0677.permutations
    pair_query1099.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair1099 677 1099 152 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query1099 holo_map152 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 64 62 70 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0688 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    64 18 62 222 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0734 ordered_query1268 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 18 64 10 222 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4172
    ordered_query4298 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 18 10 70 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4218 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0677_1415 :
    rowColumnCheck integerGrams directData pair0677 1415 = true :=
  row_decoded_column integerGrams directData pair0677 pair1415 1415 pair_query1415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1415 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0677 pair1415 10 62 25 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0677.permutations
    pair_query1415.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair1415 677 1415 152 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query1415 holo_map152 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 65 62 102 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0695 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    65 25 62 254 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0735 ordered_query1737 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 25 65 10 254 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4179
    ordered_query4365 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 25 10 102 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4219 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0677_1682 :
    rowColumnCheck integerGrams directData pair0677 1682 = true :=
  row_decoded_column integerGrams directData pair0677 pair1682 1682 pair_query1682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1682 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0677 pair1682 10 62 32 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0677.permutations
    pair_query1682.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair1682 677 1682 152 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query1682 holo_map152 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 66 62 100 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0702 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 66 32 62 252 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0736 ordered_query2206 First066Data.first066_mixed_map252
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 32 66 10 252 4 4 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4186 ordered_query4432 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 66 32 10 100 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4220 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0677_1825 :
    rowColumnCheck integerGrams directData pair0677 1825 = true :=
  row_decoded_column integerGrams directData pair0677 pair1825 1825 pair_query1825.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1825 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0677 pair1825 10 62 37 49 0 0 0 0 0 pair_query0677.permutations pair_query1825.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0677 pair1825 677 1825 152 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0677 pair_query1825 holo_map152 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 37 49 62 205 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 49 37 62 85 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 49 10 85 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4191 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 37 10 205 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4203 ordered_query2489 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0677_1855 :
    rowColumnCheck integerGrams directData pair0677 1855 = true :=
  row_decoded_column integerGrams directData pair0677 pair1855 1855 pair_query1855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1855 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0677
    pair1855 10 62 38 50 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0677.permutations pair_query1855.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0677 pair1855 677 1855 152 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0677 pair_query1855 holo_map152
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 50 62 197 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0708 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 38 62 93 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0720 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 50 10 93 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4192 ordered_query3360
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 50 38 10 197 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4204 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0677_1880 :
    rowColumnCheck integerGrams directData pair0677 1880 = true :=
  row_decoded_column integerGrams directData pair0677 pair1880 1880 pair_query1880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0677 pair1880 10 62 39 47 0 0 0 0 0 pair_query0677.permutations pair_query1880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0677 pair1880 677 1880 152 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0677 pair_query1880 holo_map152 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 39 47 62 69 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 47 39 62 221 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 47 10 221 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4193 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 39 10 69 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4201 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0677_1908 :
    rowColumnCheck integerGrams directData pair0677 1908 = true :=
  row_decoded_column integerGrams directData pair0677 pair1908 1908 pair_query1908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0677 pair1908 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0677 pair1908 10 62 40 48 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0677.permutations
    pair_query1908.permutations (row_hnum_of_cached_queries integerGrams directData pair0677 pair1908 677 1908 152 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0677
    pair_query1908 holo_map152 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 48 62 77 3 3 14 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0710 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    48 40 62 213 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0718 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 48 10 213 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4194 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    48 40 10 77 3 17 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4202 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0316 (by decide +kernel) )) scalar063_02)

theorem coefficient_0678_0192 :
    rowColumnCheck integerGrams directData pair0678 192 = true :=
  row_decoded_column integerGrams directData pair0678 pair0192 192 pair_query0192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0192 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678 pair0192 10 63 2 61 0 0 0 0 0 pair_query0678.permutations pair_query0192.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0678 pair0192 678 192 156 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0678 pair_query0192 holo_map156 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 61
    63 68 1 12 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 2 63 216 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0731 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 61 10 216 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4223 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 2 10 68 1 39 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1562 (by decide +kernel) )) scalar065_10)

theorem coefficient_0678_0317 :
    rowColumnCheck integerGrams directData pair0678 317 = true :=
  row_decoded_column integerGrams directData pair0678 pair0317 317 pair_query0317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0317 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678 pair0317 10 63 4 59 0 0 0 0 0 pair_query0678.permutations pair_query0317.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0678 pair0317 678 317 156 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0678 pair_query0317 holo_map156 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 59
    63 200 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 4 63 84 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 59 10 84 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 4 10 200 2 16 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4280 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0678_0380 :
    rowColumnCheck integerGrams directData pair0678 380 = true :=
  row_decoded_column integerGrams directData pair0678 pair0380 380 pair_query0380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0380 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0678 pair0380 10 63 5 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0678.permutations
    pair_query0380.permutations (row_hnum_of_cached_queries integerGrams directData pair0678 pair0380 678 380 156 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0678
    pair_query0380 holo_map156 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 60 63 192 2 22 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    60 5 63 92 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0730 ordered_query0398 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 5 60 10 92 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4226
    ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 5 10 192 2 16 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4281 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0475
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0678_0438 :
    rowColumnCheck integerGrams directData pair0678 438 = true :=
  row_decoded_column integerGrams directData pair0678 pair0438 438 pair_query0438.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0438 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678 pair0438 10 63 6 57 0 0 0 0 0 pair_query0678.permutations pair_query0438.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0678 pair0438 678 438 156 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0678 pair_query0438 holo_map156 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 57
    63 64 1 22 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0889 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 57 6 63 220 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 57 10 220 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4227 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 6 10 64 1 19 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0792 (by decide +kernel) )) scalar065_10)

theorem coefficient_0678_0499 :
    rowColumnCheck integerGrams directData pair0678 499 = true :=
  row_decoded_column integerGrams directData pair0678 pair0499 499 pair_query0499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0499 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678
    pair0499 10 63 7 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0678.permutations pair_query0499.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0678 pair0499 678 499 156 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0678 pair_query0499 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 58 63 72 2 22 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0677 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 7 63 212 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0728 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 58 10 212 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4228 ordered_query3896
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 7 10 72 2 16 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4279 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0475 (by decide +kernel) )) scalar056_06)

theorem coefficient_0678_0678 :
    rowColumnCheck integerGrams directData pair0678 678 = true :=
  row_decoded_column integerGrams directData pair0678 pair0678 678 pair_query0678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0678 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678
    pair0678 10 63 10 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0678.permutations pair_query0678.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0678 pair0678 678 678 156 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0678 pair_query0678 holo_map156 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 63 63 0 0 10 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 10 63 156 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0733 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 63 10 156 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4231 ordered_query4231
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 10 10 0 0 63 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4231 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0678_0895 :
    rowColumnCheck integerGrams directData pair0678 895 = true :=
  row_decoded_column integerGrams directData pair0678 pair0895 895 pair_query0895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair0895 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678
    pair0895 10 63 14 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0678.permutations pair_query0895.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0678 pair0895 678 895 156 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0678 pair_query0895 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 62 63 4 1 22 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0684 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 14 63 152 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0732 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 62 10 152 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4235
    ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 14 10 4 1 39 32 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1592
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0678_1884 :
    rowColumnCheck integerGrams directData pair0678 1884 = true :=
  row_decoded_column integerGrams directData pair0678 pair1884 1884 pair_query1884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair1884 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0678
    pair1884 10 63 39 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0678.permutations pair_query1884.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0678 pair1884 678 1884 156 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0678 pair_query1884 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 51 63 69 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0709 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 39 63 217 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0721 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 51 10 217 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4260 ordered_query3427
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 39 10 69 2 27 12 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4272 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) )) scalar056_06)

theorem coefficient_0678_1935 :
    rowColumnCheck integerGrams directData pair0678 1935 = true :=
  row_decoded_column integerGrams directData pair0678 pair1935 1935 pair_query1935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0678 pair1935 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0678 pair1935 10 63 41 49 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0678.permutations
    pair_query1935.permutations (row_hnum_of_cached_queries integerGrams directData pair0678 pair1935 678 1935 156 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0678
    pair_query1935 holo_map156 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 49 63 201 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0711 ordered_query3346 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    49 41 63 85 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0719 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 49 10 85 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4262
    ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 49 41 10 201 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4270 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0679_0679 :
    rowColumnCheck integerGrams directData pair0679 679 = true :=
  row_decoded_column integerGrams directData pair0679 pair0679 679 pair_query0679.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0679 pair0679 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0679
    pair0679 10 64 10 64 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0679.permutations pair_query0679.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0679 pair0679 679 679 222 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0679 pair_query0679 holo_map222 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 64 64 0 0 10 64 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 64 10 64 222 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0734 ordered_query0734 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 10 64 10 222 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4298 ordered_query4298 mixed_map222
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 10 10 0 0 64 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4352 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4298 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0679_1097 :
    rowColumnCheck integerGrams directData pair0679 1097 = true :=
  row_decoded_column integerGrams directData pair0679 pair1097 1097 pair_query1097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0679 pair1097 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0679
    pair1097 10 64 18 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0679.permutations pair_query1097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0679 pair1097 679 1097 222 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0679 pair_query1097 holo_map222
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 62 64 70 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0688 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 18 64 152 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0732 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 62 10 152 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4306
    ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 18 10 70 2 16 12
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4350 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0679_1235 :
    rowColumnCheck integerGrams directData pair0679 1235 = true :=
  row_decoded_column integerGrams directData pair0679 pair1235 1235 pair_query1235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0679 pair1235 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0679
    pair1235 10 64 21 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0679.permutations pair_query1235.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0679 pair1235 679 1235 222 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0679 pair_query1235 holo_map222
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 59 64 138 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0691 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 21 64 84 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0729 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 59 10 84 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4309
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 21 10 138 2 16 12
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4347 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0680_0680 :
    rowColumnCheck integerGrams directData pair0680 680 = true :=
  row_decoded_column integerGrams directData pair0680 pair0680 680 pair_query0680.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0680 pair0680 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0680
    pair0680 10 65 10 65 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0680.permutations pair_query0680.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0680 pair0680 680 680 254 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0680 pair_query0680 holo_map254 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 65 65 0 0 10 65 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 65 10 65 254 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0735 ordered_query0735 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 10 65 10 254 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4365 ordered_query4365 mixed_map254
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 10 10 0 0 65 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4420 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4365 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0680_1412 :
    rowColumnCheck integerGrams directData pair0680 1412 = true :=
  row_decoded_column integerGrams directData pair0680 pair1412 1412 pair_query1412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0680 pair1412 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0680
    pair1412 10 65 25 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0680.permutations pair_query1412.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0680 pair1412 680 1412 254 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0680 pair_query1412 holo_map254
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 62 65 102 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0695 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 25 65 152 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0732 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 62 10 152 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4380
    ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 25 10 102 2 16 12
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4417 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0680_1529 :
    rowColumnCheck integerGrams directData pair0680 1529 = true :=
  row_decoded_column integerGrams directData pair0680 pair1529 1529 pair_query1529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0680 pair1529 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0680
    pair1529 10 65 28 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0680.permutations pair_query1529.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0680 pair1529 680 1529 254 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0680 pair_query1529 holo_map254
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 59 65 170 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0698 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 28 65 84 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0729 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 59 10 84 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4383
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 28 10 170 2 16 12
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4414 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0681_0681 :
    rowColumnCheck integerGrams directData pair0681 681 = true :=
  row_decoded_column integerGrams directData pair0681 pair0681 681 pair_query0681.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0681 pair0681 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0681
    pair0681 10 66 10 66 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0681.permutations pair_query0681.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0681 pair0681 681 681 252 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0681 pair_query0681 holo_map252 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 66 66 0 0 10 66 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 66 10 66 252 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0736 ordered_query0736 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 10 66 10 252 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4432
    ordered_query4432 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 66 10 10 0 0 66 10 67
    1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4488 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4432 (by decide +kernel) )) scalar036_04)

theorem coefficient_0681_1678 :
    rowColumnCheck integerGrams directData pair0681 1678 = true :=
  row_decoded_column integerGrams directData pair0681 pair1678 1678 pair_query1678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0681 pair1678 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0681
    pair1678 10 66 32 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0681.permutations pair_query1678.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0681 pair1678 681 1678 252 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0681 pair_query1678 holo_map252
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 62 66 100 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0702 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62
    32 66 152 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0732 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 62 10 152 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4454 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 62 32 10 100 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4484 ordered_query2154 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) )) scalar036_00)

theorem coefficient_0681_1774 :
    rowColumnCheck integerGrams directData pair0681 1774 = true :=
  row_decoded_column integerGrams directData pair0681 pair1774 1774 pair_query1774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0681 pair1774 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0681
    pair1774 10 66 35 59 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0681.permutations pair_query1774.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0681 pair1774 681 1774 252 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0681 pair_query1774 holo_map252
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 59 66 168 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0705 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59
    35 66 84 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0729 ordered_query2411 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35 59 10 84 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4457 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 59 35 10 168 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4481 ordered_query2355 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
