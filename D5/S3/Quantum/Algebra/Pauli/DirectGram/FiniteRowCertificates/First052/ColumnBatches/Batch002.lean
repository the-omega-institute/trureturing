/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch002.coefficient_2166_0708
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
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

theorem coefficient_2166_0708 :
    rowColumnCheck integerGrams directData pair2166 708 = true :=
  row_decoded_column integerGrams directData pair2166 pair0708 708 pair_query0708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0708 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166 pair0708 52 60 11 37 0 0 0 0 0 pair_query2166.permutations pair_query0708.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2166 pair0708 2166 708 197 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2166 pair_query0708 holo_map197 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11
    37 60 145 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3495 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 11 60 84 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 37 52 84 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4031 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 11 52 145 2 25 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4057 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_2166_0926 :
    rowColumnCheck integerGrams directData pair2166 926 = true :=
  row_decoded_column integerGrams directData pair2166 pair0926 926 pair_query0926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0926 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2166 pair0926 52 60 15 41 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2166.permutations
    pair_query0926.permutations (row_hnum_of_cached_queries integerGrams directData pair2166 pair0926 2166 926 197 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2166
    pair_query0926 holo_map197 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 41 60 149 3 12 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3499 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    41 15 60 80 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3525 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 41 52 80 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4035 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 41 15 52 149 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4061 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_2166_2137 :
    rowColumnCheck integerGrams directData pair2166 2137 = true :=
  row_decoded_column integerGrams directData pair2166 pair2137 2137 pair_query2137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair2137 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166
    pair2137 52 60 50 62 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2166.permutations pair_query2137.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2166 pair2137 2166 2137 197 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2166 pair_query2137 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 62 60 196 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3534 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 50 60 1 1 25 23 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3546 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 62 52 1 1 33 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4070
    ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 50 52 196 2 7 6 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4082 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0202
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2166_2166 :
    rowColumnCheck integerGrams directData pair2166 2166 = true :=
  row_decoded_column integerGrams directData pair2166 pair2166 2166 pair_query2166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair2166 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166
    pair2166 52 60 52 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2166.permutations pair_query2166.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2166 pair2166 2166 2166 197 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2166 pair_query2166 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 60 60 0 0 52 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60
    52 60 197 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3544 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 60 52 197 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4072
    ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 52 52 0 0 60 52 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4072 (by decide +kernel) )) scalar056_13)

theorem coefficient_2167_0043 :
    rowColumnCheck integerGrams directData pair2167 43 = true :=
  row_decoded_column integerGrams directData pair2167 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0043 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2167 pair0043 52 61 0 43 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query2167.permutations
    pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData pair2167 pair0043 2167 43 65 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query2167
    pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 43 61 85 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query3484 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    43 0 61 20 2 22 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query3527 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 43 52 20 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query4087 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 43 0 52 85 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4130 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_2167_0300 :
    rowColumnCheck integerGrams directData pair2167 300 = true :=
  row_decoded_column integerGrams directData pair2167 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167 pair0300 52 61 4 42 0 0 0 0 0 pair_query2167.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2167 pair0300 2167 300 65 2 12 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 4 42 61 81 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 4 61 16 1 25 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 42 52 16 1 14 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4091 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 42 4 52 81 2 27 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4129 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_2167_0541 :
    rowColumnCheck integerGrams directData pair2167 541 = true :=
  row_decoded_column integerGrams directData pair2167 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167 pair0541 52 61 8 41 0 0 0 0 0 pair_query2167.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2167 pair0541 2167 541 65 2 12 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 8 41 61 17 1 15 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 8 61 80 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3525 ordered_query0597 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 41 52 80 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query4095 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41
    8 52 17 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4128 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2167_0763 :
    rowColumnCheck integerGrams directData pair2167 763 = true :=
  row_decoded_column integerGrams directData pair2167 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0763 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair0763 52 61 12 37 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query2167.permutations pair_query0763.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair0763 2167 763 65 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query2167 pair_query0763 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 37 61 21 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query3496 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 12 61 84 2 21 9 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3521 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 37 52 84 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4099
    ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 12 52 21 2 25 9 28
    (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4124 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_2167_0818 :
    rowColumnCheck integerGrams directData pair2167 818 = true :=
  row_decoded_column integerGrams directData pair2167 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0818 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair0818 52 61 13 38 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2167.permutations pair_query0818.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair0818 2167 818 65 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query0818 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 38 61 29 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3497 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 13 61 92 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3522 ordered_query0932 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 13 38 52 92 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4100 ordered_query2598
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 13 52 29 3 17 6 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4125 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_2167_0872 :
    rowColumnCheck integerGrams directData pair2167 872 = true :=
  row_decoded_column integerGrams directData pair2167 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0872 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair0872 52 61 14 39 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2167.permutations pair_query0872.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair0872 2167 872 65 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query0872 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 39 61 157 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3498 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 14 61 220 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3523 ordered_query0999 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 14 39 52 220 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4101 ordered_query2665
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 14 52 157 3 17 6 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4126 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2167_0925 :
    rowColumnCheck integerGrams directData pair2167 925 = true :=
  row_decoded_column integerGrams directData pair2167 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair0925 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair0925 52 61 15 40 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2167.permutations pair_query0925.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair0925 2167 925 65 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query0925 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 40 61 149 3 12 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3499 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 15 61 212 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3524 ordered_query1066 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 15 40 52 212 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4102 ordered_query2732
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 15 52 149 3 17 6 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4127 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2167_1265 :
    rowColumnCheck integerGrams directData pair2167 1265 = true :=
  row_decoded_column integerGrams directData pair2167 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair1265 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair1265 52 61 22 44 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2167.permutations pair_query1265.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair1265 2167 1265 65 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query1265 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 44 61 23 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3506 ordered_query3009 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44 22 61 86 3 14 4 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3528 ordered_query1535 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 22 44 52 86 3 9 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4109
    ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 22 52 23 3 16 4 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4131 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2167_1553 :
    rowColumnCheck integerGrams directData pair2167 1553 = true :=
  row_decoded_column integerGrams directData pair2167 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair1553 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair1553 52 61 29 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2167.permutations pair_query1553.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair1553 2167 1553 65 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query1553 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 45 61 55 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3513 ordered_query3076 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 45 29 61 118 3 14 4 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3529 ordered_query2004 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 29 45 52 118 3 9 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4116
    ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 45 29 52 55 3 16 4 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4132 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2167_1792 :
    rowColumnCheck integerGrams directData pair2167 1792 = true :=
  row_decoded_column integerGrams directData pair2167 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair1792 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair1792 52 61 36 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2167.permutations pair_query1792.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair1792 2167 1792 65 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query1792 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 46 61 53 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3520 ordered_query3143 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 46
    36 61 116 3 14 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3530 ordered_query2473 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 36 46 52 116 3 9 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4123 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 46 36 52 53 3 16 4 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4133 ordered_query2464 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_01)

theorem coefficient_2167_2084 :
    rowColumnCheck integerGrams directData pair2167 2084 = true :=
  row_decoded_column integerGrams directData pair2167 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair2084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167 pair2084 52 61 47 63 0 0 0 0 0 pair_query2167.permutations pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2167 pair2084 2167 2084 65 2 12 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 47 63 61 68 1 18 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0759 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 63 47 61 5 2 22 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3547 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 63 52 5 2 25 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4134 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 47 52 68 1 29 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4150 ordered_query3201 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1168 (by decide +kernel) )) scalar065_10)

theorem coefficient_2167_2153 :
    rowColumnCheck integerGrams directData pair2167 2153 = true :=
  row_decoded_column integerGrams directData pair2167 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair2153 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2167 pair2153 52 61 51 62 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2167.permutations
    pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData pair2167 pair2153 2167 2153 65 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query2167 pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 62 61 64 1 28 29 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3535 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 62 51 61 1 1 25 24 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3546 ordered_query3478
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 62 52 1 1 34 35 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4138 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 51 52 64 1 39 38 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4149
    ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1598 (by decide +kernel) )) scalar056_11)

theorem coefficient_2167_2167 :
    rowColumnCheck integerGrams directData pair2167 2167 = true :=
  row_decoded_column integerGrams directData pair2167 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair2167 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167
    pair2167 52 61 52 61 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2167.permutations pair_query2167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2167 pair2167 2167 2167 65 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query2167 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 61 61 0 0 52 61 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61
    52 61 65 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3545 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 61 52 65 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4139
    ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 61 52 52 0 0 61 52 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4148 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4139 (by decide +kernel) )) scalar056_15)

theorem coefficient_2167_2177 :
    rowColumnCheck integerGrams directData pair2167 2177 = true :=
  row_decoded_column integerGrams directData pair2167 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2167 pair2177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2167 pair2177 52 61 53 57 0 0 0 0 0 pair_query2167.permutations pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2167 pair2177 2167 2177 65 2 12 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2167 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 53 57 61 4 1 28 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 57 53 61 69 2 21 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 57 52 69 2 26 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4140 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 53 52 4 1 19 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4144 ordered_query3603 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0798 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0037 :
    rowColumnCheck integerGrams directData pair2168 37 = true :=
  row_decoded_column integerGrams directData pair2168 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0037 52 62 0 37 0 0 0 0 0 pair_query2168.permutations pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0037 2168 37 1 1 15 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 37
    62 85 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3484 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 0 62 84 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 37 52 84 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4154 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 0 52 85 2 25 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4191 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0104 :
    rowColumnCheck integerGrams directData pair2168 104 = true :=
  row_decoded_column integerGrams directData pair2168 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0104 52 62 1 38 0 0 0 0 0 pair_query2168.permutations pair_query0104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0104 2168 104 1 1 15 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0104 holo_map001 holo_dim1 holo_nums1 entry_holo1_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1
    38 62 93 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 38 1 62 92 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3522 ordered_query0129 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 1 38 52 92 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4155 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 1 52 93 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4192 ordered_query0119 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0170 :
    rowColumnCheck integerGrams directData pair2168 170 = true :=
  row_decoded_column integerGrams directData pair2168 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0170 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0170 52 62 2 39 0 0 0 0 0 pair_query2168.permutations pair_query0170.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0170 2168 170 1 1 15 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0170 holo_map001 holo_dim1 holo_nums1 entry_holo1_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2
    39 62 221 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 39 2 62 220 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3523 ordered_query0196 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 2 39 52 220 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4156 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 2 52 221 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4193 ordered_query0186 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0235 :
    rowColumnCheck integerGrams directData pair2168 235 = true :=
  row_decoded_column integerGrams directData pair2168 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0235 52 62 3 40 0 0 0 0 0 pair_query2168.permutations pair_query0235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0235 2168 235 1 1 15 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0235 holo_map001 holo_dim1 holo_nums1 entry_holo1_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3
    40 62 213 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 40 3 62 212 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3524 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 40 52 212 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4157 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 3 52 213 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4194 ordered_query0253 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0299 :
    rowColumnCheck integerGrams directData pair2168 299 = true :=
  row_decoded_column integerGrams directData pair2168 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0299 52 62 4 41 0 0 0 0 0 pair_query2168.permutations pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0299 2168 299 1 1 15 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4
    41 62 81 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query2809 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 41 4 62 80 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3525 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 41 52 80 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4158 ordered_query2799
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 41 4 52 81 2 26 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4195 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0542 :
    rowColumnCheck integerGrams directData pair2168 542 = true :=
  row_decoded_column integerGrams directData pair2168 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0542 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0542 52 62 8 42 0 0 0 0 0 pair_query2168.permutations pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0542 2168 542 1 1 15 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    42 62 17 1 15 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0625 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 8 62 16 1 25 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 42 52 16 1 15 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4162 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 8 52 17 1 35 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4196 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1405 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0769 :
    rowColumnCheck integerGrams directData pair2168 769 = true :=
  row_decoded_column integerGrams directData pair2168 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0769 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0769 52 62 12 43 0 0 0 0 0 pair_query2168.permutations pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0769 2168 769 1 1 15 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12
    43 62 21 2 18 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 43 12 62 20 2 22 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3527 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 43 52 20 2 18 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query2933
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 12 52 21 2 26 9 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4197 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_0980 :
    rowColumnCheck integerGrams directData pair2168 980 = true :=
  row_decoded_column integerGrams directData pair2168 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair0980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair0980 52 62 16 44 0 0 0 0 0 pair_query2168.permutations pair_query0980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair0980 2168 980 1 1 15 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query0980 holo_map001 holo_dim1 holo_nums1 entry_holo1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16
    44 62 87 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query3010 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 44 16 62 86 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3528 ordered_query1134 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 16 44 52 86 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4170 ordered_query3000
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 44 16 52 87 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4198 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_1310 :
    rowColumnCheck integerGrams directData pair2168 1310 = true :=
  row_decoded_column integerGrams directData pair2168 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair1310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair1310 52 62 23 45 0 0 0 0 0 pair_query2168.permutations pair_query1310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair1310 2168 1310 1 1 15 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query1310 holo_map001 holo_dim1 holo_nums1 entry_holo1_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23
    45 62 119 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query3077 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 45 23 62 118 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3529 ordered_query1603 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 23 45 52 118 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4177 ordered_query3067
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 45 23 52 119 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4199 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_1591 :
    rowColumnCheck integerGrams directData pair2168 1591 = true :=
  row_decoded_column integerGrams directData pair2168 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair1591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168 pair1591 52 62 30 46 0 0 0 0 0 pair_query2168.permutations pair_query1591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2168 pair1591 2168 1591 1 1 15 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query1591 holo_map001 holo_dim1 holo_nums1 entry_holo1_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30
    46 62 117 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3514 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 46 30 62 116 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3530 ordered_query2072 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 30 46 52 116 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4184 ordered_query3134
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 46 30 52 117 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4200 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2168_2078 :
    rowColumnCheck integerGrams directData pair2168 2078 = true :=
  row_decoded_column integerGrams directData pair2168 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2078 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2078 52 62 47 57 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2168.permutations
    pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2078 2168 2078 1 1 15 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 57 62 68 1 18 9 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3531 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    57 47 62 69 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3541 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 57 52 69 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query4201
    ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 47 52 68 1 19 8 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query4211 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0768
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2168_2098 :
    rowColumnCheck integerGrams directData pair2168 2098 = true :=
  row_decoded_column integerGrams directData pair2168 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2098 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2098 52 62 48 58 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2168.permutations
    pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2098 2168 2098 1 1 15 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 58 62 76 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3532 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    58 48 62 77 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3542 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 58 52 77 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4202
    ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 48 52 76 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4212 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2168_2117 :
    rowColumnCheck integerGrams directData pair2168 2117 = true :=
  row_decoded_column integerGrams directData pair2168 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2117 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2117 52 62 49 59 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2168.permutations
    pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2117 2168 2117 1 1 15 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 59 62 204 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3533 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    59 49 62 205 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3543 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 59 52 205 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4203
    ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 49 52 204 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4213 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2168_2135 :
    rowColumnCheck integerGrams directData pair2168 2135 = true :=
  row_decoded_column integerGrams directData pair2168 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2135 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2135 52 62 50 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2168.permutations
    pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2135 2168 2135 1 1 15 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 60 62 196 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3534 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    60 50 62 197 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3544 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 50 60 52 197 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4204
    ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 50 52 196 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4214 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2168_2152 :
    rowColumnCheck integerGrams directData pair2168 2152 = true :=
  row_decoded_column integerGrams directData pair2168 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2152 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2152 52 62 51 61 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2168.permutations
    pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2152 2168 2152 1 1 15 14 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 61 62 64 1 28 39 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3535 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    61 51 62 65 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3545 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 51 61 52 65 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query4205 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    61 51 52 64 1 29 38 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4215 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1198 (by decide +kernel) )) scalar065_13)

theorem coefficient_2168_2168 :
    rowColumnCheck integerGrams directData pair2168 2168 = true :=
  row_decoded_column integerGrams directData pair2168 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2168 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2168
    pair2168 52 62 52 62 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2168.permutations pair_query2168.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2168 pair2168 2168 2168 1 1 15 15 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2168 pair_query2168 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 62 62 0 0 52 62 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62
    52 62 1 1 25 25 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3546 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 62 52 1 1 35 35 40 1 1 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query4206 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 52 52 0 0 62 52 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4216 ordered_query3536 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4206 (by decide +kernel) )) scalar065_14)

theorem coefficient_2168_2183 :
    rowColumnCheck integerGrams directData pair2168 2183 = true :=
  row_decoded_column integerGrams directData pair2168 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2183 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2183 52 62 53 63 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2168.permutations
    pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2183 2168 2183 1 1 15 16 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 63 62 4 1 28 39 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3537 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    63 53 62 5 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3547 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 63 52 5 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4207
    ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 53 52 4 1 29 38 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4217 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1198
    (by decide +kernel) )) scalar065_13)

theorem coefficient_2168_2197 :
    rowColumnCheck integerGrams directData pair2168 2197 = true :=
  row_decoded_column integerGrams directData pair2168 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2197 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2197 52 62 54 64 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2168.permutations
    pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2197 2168 2197 1 1 15 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 64 62 70 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3538 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    64 54 62 71 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3548 ordered_query3680 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 54 64 52 71 3 16 17 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4208
    ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 54 52 70 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4218 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2168_2210 :
    rowColumnCheck integerGrams directData pair2168 2210 = true :=
  row_decoded_column integerGrams directData pair2168 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2210 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2210 52 62 55 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2168.permutations
    pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2210 2168 2210 1 1 15 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 65 62 102 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3539 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    65 55 62 103 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3549 ordered_query3747 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 55 65 52 103 3 16 17 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4209
    ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 55 52 102 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4219 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2168_2222 :
    rowColumnCheck integerGrams directData pair2168 2222 = true :=
  row_decoded_column integerGrams directData pair2168 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2168 pair2222 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2168 pair2222 52 62 56 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2168.permutations
    pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData pair2168 pair2222 2168 2222 1 1 15 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2168
    pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56 66 62 100 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3540 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 66 56 62 101 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3550 ordered_query3814 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 56 66 52 101 3 16 17 18 1 1 (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4210 ordered_query4474 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 66 56 52 100 2 7 15 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4220 ordered_query3804
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211 (by decide +kernel) )) scalar065_12)

theorem coefficient_2169_0041 :
    rowColumnCheck integerGrams directData pair2169 41 = true :=
  row_decoded_column integerGrams directData pair2169 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0041 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2169
    pair0041 52 63 0 41 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query2169.permutations pair_query0041.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2169 pair0041 2169 41 5 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query2169 pair_query0041 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 41 63 85 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3484
    ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 0 63 80 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3525 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 41 52 80 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4221
    ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 0 52 85 2 27 0 28
    1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4262 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_04)

theorem coefficient_2169_0295 :
    rowColumnCheck integerGrams directData pair2169 295 = true :=
  row_decoded_column integerGrams directData pair2169 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0295 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair0295 52 63 4 37 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query2169.permutations
    pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair0295 2169 295 5 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 37 63 81 2 18 20 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3488 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 4 63 84 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3521 ordered_query0331
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 37 52 84 2 19 24 28 (-1) (-1)
    (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4225 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 4 52 81 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4258
    ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_2169_0358 :
    rowColumnCheck integerGrams directData pair2169 358 = true :=
  row_decoded_column integerGrams directData pair2169 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0358 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair0358 52 63 5 38 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2169.permutations
    pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair0358 2169 358 5 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 38 63 89 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3489 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 38 5 63 92 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3522 ordered_query0398 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 5 38 52 92 3 13 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4226 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 38 5 52 89 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4259 ordered_query0387 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_2169_0420 :
    rowColumnCheck integerGrams directData pair2169 420 = true :=
  row_decoded_column integerGrams directData pair2169 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0420 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair0420 52 63 6 39 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2169.permutations
    pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair0420 2169 420 5 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 39 63 217 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3490 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 39 6 63 220 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3523 ordered_query0465 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 39 52 220 3 13 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4227 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 39 6 52 217 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4260 ordered_query0454 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_2169_0481 :
    rowColumnCheck integerGrams directData pair2169 481 = true :=
  row_decoded_column integerGrams directData pair2169 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0481 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair0481 52 63 7 40 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2169.permutations
    pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair0481 2169 481 5 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 40 63 209 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3491 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 40 7 63 212 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3524 ordered_query0532 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 40 52 212 3 13 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4228 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 40 7 52 209 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4261 ordered_query0521 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_2169_0543 :
    rowColumnCheck integerGrams directData pair2169 543 = true :=
  row_decoded_column integerGrams directData pair2169 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2169 pair0543 52 63 8 43 0 0 0 0 0 pair_query2169.permutations pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2169 pair0543 2169 543 5 2 12 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2169 pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    43 63 17 1 15 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0626 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 43 8 63 20 2 22 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3527 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 43 52 20 2 19 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query2933
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 8 52 17 1 36 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4264 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1445 (by decide +kernel) )) scalar065_10)

theorem coefficient_2169_0768 :
    rowColumnCheck integerGrams directData pair2169 768 = true :=
  row_decoded_column integerGrams directData pair2169 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair0768 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2169 pair0768 52 63 12 42 0 0 0 0 0 pair_query2169.permutations pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2169 pair0768 2169 768 5 2 12 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2169 pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12
    42 63 21 2 18 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 12 63 16 1 25 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 42 52 16 1 16 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4233 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0675 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 12 52 21 2 27 9 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4263 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_2169_1174 :
    rowColumnCheck integerGrams directData pair2169 1174 = true :=
  row_decoded_column integerGrams directData pair2169 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair1174 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair1174 52 63 20 44 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2169.permutations
    pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair1174 2169 1174 5 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 44 63 83 3 9 15 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3504 ordered_query3011 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 44 20 63 86 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3528 ordered_query1403
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 20 44 52 86 3 10 17 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4241 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 44 20 52 83 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4265
    ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_2169_1476 :
    rowColumnCheck integerGrams directData pair2169 1476 = true :=
  row_decoded_column integerGrams directData pair2169 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair1476 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair1476 52 63 27 45 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2169.permutations
    pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair1476 2169 1476 5 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 45 63 115 3 9 15 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3511 ordered_query3078 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 45 27 63 118 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3529 ordered_query1872
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 27 45 52 118 3 10 17 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4248 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 45 27 52 115 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query4266 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_2169_1729 :
    rowColumnCheck integerGrams directData pair2169 1729 = true :=
  row_decoded_column integerGrams directData pair2169 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair1729 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2169 pair1729 52 63 34 46 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2169.permutations
    pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair1729 2169 1729 5 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 46 63 113 3 9 15 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3518 ordered_query3145 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 46 34 63 116 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3530 ordered_query2341
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 34 46 52 116 3 10 17 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4255 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 46 34 52 113 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query4267 ordered_query2330 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_2169_2082 :
    rowColumnCheck integerGrams directData pair2169 2082 = true :=
  row_decoded_column integerGrams directData pair2169 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair2082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2169 pair2082 52 63 47 61 0 0 0 0 0 pair_query2169.permutations pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2169 pair2082 2169 2082 5 2 12 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2169 pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    47 61 63 68 1 18 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0749 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 61 47 63 65 2 22 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3545 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 61 52 65 2 25 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4268 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 47 52 68 1 39 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query3201 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1568 (by decide +kernel) )) scalar065_10)

theorem coefficient_2169_2148 :
    rowColumnCheck integerGrams directData pair2169 2148 = true :=
  row_decoded_column integerGrams directData pair2169 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair2148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2169 pair2148 52 63 51 57 0 0 0 0 0 pair_query2169.permutations pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2169 pair2148 2169 2148 5 2 12 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2169 pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    51 57 63 64 1 28 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 57 51 63 69 2 21 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 57 52 69 2 27 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4272 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 51 52 64 1 19 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query3469
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0798 (by decide +kernel) )) scalar065_10)

theorem coefficient_2169_2169 :
    rowColumnCheck integerGrams directData pair2169 2169 = true :=
  row_decoded_column integerGrams directData pair2169 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair2169 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2169
    pair2169 52 63 52 63 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2169.permutations pair_query2169.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2169 pair2169 2169 2169 5 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2169 pair_query2169 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 63 63 0 0 52 63 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 63
    52 63 5 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3547 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 52 63 52 5 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4273
    ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 52 52 0 0 63 52 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4284 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4273 (by decide +kernel) )) scalar056_15)

theorem coefficient_2169_2182 :
    rowColumnCheck integerGrams directData pair2169 2182 = true :=
  row_decoded_column integerGrams directData pair2169 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2169 pair2182 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2169 pair2182 52 63 53 62 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2169.permutations
    pair_query2182.permutations (row_hnum_of_cached_queries integerGrams directData pair2169 pair2182 2169 2182 5 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query2169
    pair_query2182 holo_map005 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 62 63 4 1 28 29 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query3537 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    62 53 63 1 1 25 26 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3546 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 62 52 1 1 36 35 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query4274 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1475 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 62 53 52 4 1 39 38 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4283 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1598 (by decide +kernel) )) scalar056_11)

theorem coefficient_2170_0544 :
    rowColumnCheck integerGrams directData pair2170 544 = true :=
  row_decoded_column integerGrams directData pair2170 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair0544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170 pair0544 52 64 8 44 0 0 0 0 0 pair_query2170.permutations pair_query0544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2170 pair0544 2170 544 71 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2170 pair_query0544 holo_map071 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 44
    64 17 1 15 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0627 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 44 8 64 86 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3528 ordered_query0600 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 8 44 52 86 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4296 ordered_query3000
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 8 52 17 1 37 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4332 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1485 (by decide +kernel) )) scalar065_10)

theorem coefficient_2170_0978 :
    rowColumnCheck integerGrams directData pair2170 978 = true :=
  row_decoded_column integerGrams directData pair2170 pair0978 978 pair_query0978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair0978 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170 pair0978 52 64 16 42 0 0 0 0 0 pair_query2170.permutations pair_query0978.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2170 pair0978 2170 978 71 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2170 pair_query0978 holo_map071 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16
    42 64 87 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query2878 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 16 64 16 1 25 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 42 52 16 1 17 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4304 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 42 16 52 87 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4330 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2170_1173 :
    rowColumnCheck integerGrams directData pair2170 1173 = true :=
  row_decoded_column integerGrams directData pair2170 pair1173 1173 pair_query1173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair1173 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170
    pair1173 52 64 20 43 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2170.permutations pair_query1173.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2170 pair1173 2170 1173 71 3 7 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2170 pair_query1173 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 43 64 83 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3504 ordered_query2945 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 20 64 20 2 22 5 28
    (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3527 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 43 52 20 2 14 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4308
    ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 43 20 52 83 3 17 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4331 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2170_1213 :
    rowColumnCheck integerGrams directData pair2170 1213 = true :=
  row_decoded_column integerGrams directData pair2170 pair1213 1213 pair_query1213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair1213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170 pair1213 52 64 21 37 0 0 0 0 0 pair_query2170.permutations pair_query1213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2170 pair1213 2170 1213 71 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2170 pair_query1213 holo_map071 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21
    37 64 19 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3505 ordered_query2543 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 21 64 84 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 37 52 84 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4309 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 21 52 19 2 25 6 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4325 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )) scalar065_10)

theorem coefficient_2170_1262 :
    rowColumnCheck integerGrams directData pair2170 1262 = true :=
  row_decoded_column integerGrams directData pair2170 pair1262 1262 pair_query1262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair1262 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2170 pair1262 52 64 22 41 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2170.permutations
    pair_query1262.permutations (row_hnum_of_cached_queries integerGrams directData pair2170 pair1262 2170 1262 71 3 7 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2170
    pair_query1262 holo_map071 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 41 64 23 3 9 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3506 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    41 22 64 80 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3525 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22 41 52 80 2 14 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4310 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 41 22 52 23 3 17 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4329 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_01)

theorem coefficient_2170_1516 :
    rowColumnCheck integerGrams directData pair2170 1516 = true :=
  row_decoded_column integerGrams directData pair2170 pair1516 1516 pair_query1516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair1516 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170
    pair1516 52 64 28 46 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2170.permutations pair_query1516.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2170 pair1516 2170 1516 71 3 7 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2170 pair_query1516 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 28 46 64 51 2 15 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3512 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 46
    28 64 116 3 14 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3530 ordered_query1940 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 28 46 52 116 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4316 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 46 28 52 51 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4334 ordered_query1928 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) )) scalar056_06)

theorem coefficient_2170_1760 :
    rowColumnCheck integerGrams directData pair2170 1760 = true :=
  row_decoded_column integerGrams directData pair2170 pair1760 1760 pair_query1760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair1760 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2170 pair1760 52 64 35 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2170.permutations
    pair_query1760.permutations (row_hnum_of_cached_queries integerGrams directData pair2170 pair1760 2170 1760 71 3 7 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2170
    pair_query1760 holo_map071 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35 45 64 49 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3519 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 45 35 64 118 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3529 ordered_query2409 First066Data.first066_mixed_map118
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 35 45 52 118 3 12 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4323 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 45 35 52 49 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4333 ordered_query2397
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) )) scalar056_02)

theorem coefficient_2170_2170 :
    rowColumnCheck integerGrams directData pair2170 2170 = true :=
  row_decoded_column integerGrams directData pair2170 pair2170 2170 pair_query2170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair2170 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170
    pair2170 52 64 52 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2170.permutations pair_query2170.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2170 pair2170 2170 2170 71 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2170 pair_query2170 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 64 64 0 0 52 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 64
    52 64 71 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3548 ordered_query3548 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 52 64 52 71 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4340
    ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 52 52 0 0 64 52 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4340 (by decide +kernel) )) scalar056_13)

theorem coefficient_2170_2195 :
    rowColumnCheck integerGrams directData pair2170 2195 = true :=
  row_decoded_column integerGrams directData pair2170 pair2195 2195 pair_query2195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2170 pair2195 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2170
    pair2195 52 64 54 62 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2170.permutations pair_query2195.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2170 pair2195 2170 2195 71 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2170 pair_query2195 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 62 64 70 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3538 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 54 64 1 1 25 27 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3546 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 62 52 1 1 37 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4342
    ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 54 52 70 2 16 15
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4350 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2171_0545 :
    rowColumnCheck integerGrams directData pair2171 545 = true :=
  row_decoded_column integerGrams directData pair2171 pair0545 545 pair_query0545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair0545 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171 pair0545 52 65 8 45 0 0 0 0 0 pair_query2171.permutations pair_query0545.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2171 pair0545 2171 545 103 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2171 pair_query0545 holo_map103 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    45 65 17 1 15 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0628 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 45 8 65 118 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3529 ordered_query0601 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 8 45 52 118 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4363 ordered_query3067
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 8 52 17 1 38 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4400 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1525 (by decide +kernel) )) scalar065_10)

theorem coefficient_2171_1222 :
    rowColumnCheck integerGrams directData pair2171 1222 = true :=
  row_decoded_column integerGrams directData pair2171 pair1222 1222 pair_query1222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair1222 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2171 pair1222 52 65 21 46 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2171.permutations
    pair_query1222.permutations (row_hnum_of_cached_queries integerGrams directData pair2171 pair1222 2171 1222 103 3 7 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2171
    pair_query1222 holo_map103 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21 46 65 19 2 15 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3505 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 46 21 65 116 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3530 ordered_query1472 First066Data.first066_mixed_map116
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 21 46 52 116 3 12 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4376 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 46 21 52 19 2 26 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4401 ordered_query1459
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) )) scalar056_02)

theorem coefficient_2171_1307 :
    rowColumnCheck integerGrams directData pair2171 1307 = true :=
  row_decoded_column integerGrams directData pair2171 pair1307 1307 pair_query1307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair1307 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171 pair1307 52 65 23 42 0 0 0 0 0 pair_query2171.permutations pair_query1307.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2171 pair1307 2171 1307 103 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2171 pair_query1307 holo_map103 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23
    42 65 119 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query2879 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 23 65 16 1 25 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 42 52 16 1 18 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4378 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 42 23 52 119 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4397 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2171_1474 :
    rowColumnCheck integerGrams directData pair2171 1474 = true :=
  row_decoded_column integerGrams directData pair2171 pair1474 1474 pair_query1474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair1474 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171
    pair1474 52 65 27 43 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2171.permutations pair_query1474.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2171 pair1474 2171 1474 103 3 7 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2171 pair_query1474 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 43 65 115 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3511 ordered_query2946 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 27 65 20 2 22 6 28
    (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3527 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 43 52 20 2 15 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4382
    ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 43 27 52 115 3 17 4
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4398 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2171_1507 :
    rowColumnCheck integerGrams directData pair2171 1507 = true :=
  row_decoded_column integerGrams directData pair2171 pair1507 1507 pair_query1507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair1507 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171 pair1507 52 65 28 37 0 0 0 0 0 pair_query2171.permutations pair_query1507.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2171 pair1507 2171 1507 103 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2171 pair_query1507 holo_map103 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 28
    37 65 51 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3512 ordered_query2544 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 28 65 84 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 37 52 84 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4383 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 28 52 51 2 25 6 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4392 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )) scalar065_10)

theorem coefficient_2171_1549 :
    rowColumnCheck integerGrams directData pair2171 1549 = true :=
  row_decoded_column integerGrams directData pair2171 pair1549 1549 pair_query1549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair1549 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2171 pair1549 52 65 29 41 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2171.permutations
    pair_query1549.permutations (row_hnum_of_cached_queries integerGrams directData pair2171 pair1549 2171 1549 103 3 7 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2171
    pair_query1549 holo_map103 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 41 65 55 3 9 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3513 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    41 29 65 80 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3525 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 29 41 52 80 2 15 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4384 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 41 29 52 55 3 17 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4396 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_01)

theorem coefficient_2171_1759 :
    rowColumnCheck integerGrams directData pair2171 1759 = true :=
  row_decoded_column integerGrams directData pair2171 pair1759 1759 pair_query1759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair1759 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171
    pair1759 52 65 35 44 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2171.permutations pair_query1759.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2171 pair1759 2171 1759 103 3 7 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2171 pair_query1759 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35 44 65 49 2 15 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3519 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44
    35 65 86 3 14 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3528 ordered_query2410 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 35 44 52 86 3 12 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4390 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 44 35 52 49 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4399 ordered_query2397 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) )) scalar056_06)

theorem coefficient_2171_2171 :
    rowColumnCheck integerGrams directData pair2171 2171 = true :=
  row_decoded_column integerGrams directData pair2171 pair2171 2171 pair_query2171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair2171 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171
    pair2171 52 65 52 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2171.permutations pair_query2171.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2171 pair2171 2171 2171 103 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2171 pair_query2171 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 65 65 0 0 52 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3549 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 65
    52 65 103 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3549 ordered_query3549 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 52 65 52 103 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4407
    ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 52 52 0 0 65 52 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4407 (by decide +kernel) )) scalar056_13)

theorem coefficient_2171_2207 :
    rowColumnCheck integerGrams directData pair2171 2207 = true :=
  row_decoded_column integerGrams directData pair2171 pair2207 2207 pair_query2207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2171 pair2207 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2171
    pair2207 52 65 55 62 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2171.permutations pair_query2207.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2171 pair2207 2171 2207 103 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2171 pair_query2207 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 62 65 102 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3539 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 55 65 1 1 25 28 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3546 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 62 52 1 1 38 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4410
    ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 55 52 102 2 16 15
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4417 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2172_0546 :
    rowColumnCheck integerGrams directData pair2172 546 = true :=
  row_decoded_column integerGrams directData pair2172 pair0546 546 pair_query0546.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2172 pair0546 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2172 pair0546 52 66 8 46 0 0 0 0 0 pair_query2172.permutations pair_query0546.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2172 pair0546 2172 546 101 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2172 pair_query0546 holo_map101 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    46 66 17 1 15 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0629 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 46 8 66 116 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3530 ordered_query0602 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 8 46 52 116 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4430 ordered_query3134
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 8 52 17 1 39 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4468 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1565 (by decide +kernel) )) scalar065_10)

theorem coefficient_2172_1221 :
    rowColumnCheck integerGrams directData pair2172 1221 = true :=
  row_decoded_column integerGrams directData pair2172 pair1221 1221 pair_query1221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2172 pair1221 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2172
    pair1221 52 66 21 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2172.permutations pair_query1221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2172 pair1221 2172 1221 101 3 7 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2172 pair_query1221 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21 45 66 19 2 15 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3505 ordered_query3081 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 45
    21 66 118 3 14 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3529 ordered_query1473 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 21 45 52 118 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4443 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 45 21 52 19 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4467 ordered_query1459 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
