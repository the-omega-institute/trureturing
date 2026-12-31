/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch007.coefficient_0607_0607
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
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

theorem coefficient_0607_0607 :
    rowColumnCheck integerGrams directData pair0607 607 = true :=
  row_decoded_column integerGrams directData pair0607 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0607 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607
    pair0607 9 49 9 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0607.permutations pair_query0607.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0607 pair0607 607 607 213 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0607 pair_query0607 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 49 49 0 0 9 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 9
    49 213 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0652 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 49 9 213 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3292
    ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 9 9 0 0 49 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3292 (by decide +kernel) )) scalar056_13)

theorem coefficient_0607_0663 :
    rowColumnCheck integerGrams directData pair0607 663 = true :=
  row_decoded_column integerGrams directData pair0607 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0663 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607
    pair0663 9 49 10 48 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0607.permutations pair_query0663.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0607 pair0663 607 663 213 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0607 pair_query0663
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 48 49 128 1 32 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0613 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    48 10 49 85 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0651 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 48 9 85 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3293
    ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 10 9 128 1 28 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1142
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0607_0718 :
    rowColumnCheck integerGrams directData pair0607 718 = true :=
  row_decoded_column integerGrams directData pair0607 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607 pair0718 9 49 11 47 0 0 0 0 0 pair_query0607.permutations pair_query0718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0607 pair0718 607 718 213 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0607 pair_query0718 holo_map213 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11
    47 49 136 1 22 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0888 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 47 11 49 93 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 47 9 93 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3294 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 11 9 136 1 18 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0746
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0752 (by decide +kernel) )) scalar065_10)

theorem coefficient_0607_0936 :
    rowColumnCheck integerGrams directData pair0607 936 = true :=
  row_decoded_column integerGrams directData pair0607 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair0936 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607
    pair0936 9 49 15 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0607.permutations pair_query0936.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0607 pair0936 607 936 213 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0607 pair_query0936
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 51 49 140 2 22 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0618 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    51 15 49 89 3 5 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0654 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 51 9 89 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3298
    ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 15 9 140 2 6 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3334 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0607_1922 :
    rowColumnCheck integerGrams directData pair0607 1922 = true :=
  row_decoded_column integerGrams directData pair0607 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair1922 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0607
    pair1922 9 49 40 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0607.permutations pair_query1922.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0607 pair1922 607 1922 213 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0607 pair_query1922
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 62 49 205 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0643 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    62 40 49 24 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0665 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 62 9 24 2 22 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3323 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 62 40 9 205 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3345 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_0607_1971 :
    rowColumnCheck integerGrams directData pair0607 1971 = true :=
  row_decoded_column integerGrams directData pair0607 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0607 pair1971 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0607 pair1971 9 49 42 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0607.permutations
    pair_query1971.permutations (row_hnum_of_cached_queries integerGrams directData pair0607 pair1971 607 1971 213 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0607
    pair_query1971 holo_map213 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 60 49 9 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0645 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    60 42 49 220 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0663 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 42 60 9 220 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3325 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    60 42 9 9 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3343 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0628 (by decide +kernel) )) scalar056_02)

theorem coefficient_0608_0183 :
    rowColumnCheck integerGrams directData pair0608 183 = true :=
  row_decoded_column integerGrams directData pair0608 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608 pair0183 9 50 2 52 0 0 0 0 0 pair_query0608.permutations pair_query0183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0608 pair0183 608 183 221 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0608 pair_query0183 holo_map221 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2
    52 50 196 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 52 2 50 25 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0655 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 52 9 25 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 2 9 196 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0608_0434 :
    rowColumnCheck integerGrams directData pair0608 434 = true :=
  row_decoded_column integerGrams directData pair0608 pair0434 434 pair_query0434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0434 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608
    pair0434 9 50 6 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0608.permutations pair_query0434.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0608 pair0434 608 434 221 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0608 pair_query0434
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 53 50 192 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0609 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 6 50 29 3 5 3 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0656 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 53 9 29 3 10 13 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3356 ordered_query3560 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 6 9 192 2 6 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) )) scalar056_06)

theorem coefficient_0608_0549 :
    rowColumnCheck integerGrams directData pair0608 549 = true :=
  row_decoded_column integerGrams directData pair0608 pair0549 549 pair_query0549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0549 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608 pair0549 9 50 8 49 0 0 0 0 0 pair_query0608.permutations pair_query0549.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0608 pair0549 608 549 221 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0608 pair_query0549 holo_map221 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8
    49 50 8 1 12 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0508 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 49 8 50 213 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0652 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 8 49 9 213 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3358 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 8 9 8 1 38 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1522 (by decide +kernel) )) scalar065_10)

theorem coefficient_0608_0608 :
    rowColumnCheck integerGrams directData pair0608 608 = true :=
  row_decoded_column integerGrams directData pair0608 pair0608 608 pair_query0608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0608 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608
    pair0608 9 50 9 50 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0608.permutations pair_query0608.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0608 pair0608 608 608 221 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0608 pair_query0608 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 50 50 0 0 9 50 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 9
    50 221 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0653 ordered_query0653 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 50 9 221 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3359
    ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 9 9 0 0 50 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3359 (by decide +kernel) )) scalar056_13)

theorem coefficient_0608_0662 :
    rowColumnCheck integerGrams directData pair0608 662 = true :=
  row_decoded_column integerGrams directData pair0608 pair0662 662 pair_query0662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0662 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608 pair0662 9 50 10 47 0 0 0 0 0 pair_query0608.permutations pair_query0662.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0608 pair0662 608 662 221 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0608 pair_query0662 holo_map221 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10
    47 50 128 1 32 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 47 10 50 93 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 47 9 93 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3360 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 10 9 128 1 18 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0679
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0742 (by decide +kernel) )) scalar065_10)

theorem coefficient_0608_0719 :
    rowColumnCheck integerGrams directData pair0608 719 = true :=
  row_decoded_column integerGrams directData pair0608 pair0719 719 pair_query0719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0719 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608
    pair0719 9 50 11 48 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0608.permutations pair_query0719.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0608 pair0719 608 719 221 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0608 pair_query0719
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 48 50 136 1 22 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0614 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    48 11 50 85 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0651 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 48 9 85 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3361
    ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 11 9 136 1 38 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1552
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0608_0884 :
    rowColumnCheck integerGrams directData pair0608 884 = true :=
  row_decoded_column integerGrams directData pair0608 pair0884 884 pair_query0884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair0884 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0608 pair0884 9 50 14 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0608.permutations
    pair_query0884.permutations (row_hnum_of_cached_queries integerGrams directData pair0608 pair0884 608 884 221 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0608
    pair_query0884 holo_map221 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 51 50 132 2 23 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    51 14 50 89 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0654 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 51 9 89 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3364
    ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 14 9 132 2 6 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3401 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0608_1895 :
    rowColumnCheck integerGrams directData pair0608 1895 = true :=
  row_decoded_column integerGrams directData pair0608 pair1895 1895 pair_query1895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair1895 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0608 pair1895 9 50 39 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0608.permutations
    pair_query1895.permutations (row_hnum_of_cached_queries integerGrams directData pair0608 pair1895 608 1895 221 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0608
    pair_query1895 holo_map221 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 62 50 197 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0642 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    62 39 50 24 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0665 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 62 9 24 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3389 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 62 39 9 197 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3412 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0608_1970 :
    rowColumnCheck integerGrams directData pair0608 1970 = true :=
  row_decoded_column integerGrams directData pair0608 pair1970 1970 pair_query1970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0608 pair1970 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0608
    pair1970 9 50 42 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0608.permutations pair_query1970.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0608 pair1970 608 1970 221 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0608 pair_query1970
    holo_map221 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 59 50 9 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0645 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 42 50 212 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0662 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 59 9 212 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3392 ordered_query3962
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 42 9 9 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3409 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0609_0119 :
    rowColumnCheck integerGrams directData pair0609 119 = true :=
  row_decoded_column integerGrams directData pair0609 pair0119 119 pair_query0119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609 pair0119 9 51 1 53 0 0 0 0 0 pair_query0609.permutations pair_query0119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0609 pair0119 609 119 89 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0609 pair_query0119 holo_map089 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1
    53 51 68 1 11 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 53 1 51 29 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0656 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 53 9 29 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 1 9 68 1 28 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0609_0372 :
    rowColumnCheck integerGrams directData pair0609 372 = true :=
  row_decoded_column integerGrams directData pair0609 pair0372 372 pair_query0372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0372 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609
    pair0372 9 51 5 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0609.permutations pair_query0372.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0609 pair0372 609 372 89 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0609 pair_query0372
    holo_map089 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 52 51 64 1 21 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0608 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0868 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    52 5 51 25 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0655 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 52 9 25 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3422
    ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 5 9 64 1 38 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1551
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0609_0609 :
    rowColumnCheck integerGrams directData pair0609 609 = true :=
  row_decoded_column integerGrams directData pair0609 pair0609 609 pair_query0609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0609 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609
    pair0609 9 51 9 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0609.permutations pair_query0609.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0609 pair0609 609 609 89 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0609 pair_query0609 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 51 51 0 0 9 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 51 9
    51 89 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0654 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 51 9 89 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3426
    ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 9 9 0 0 51 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3426 (by decide +kernel) )) scalar056_13)

theorem coefficient_0609_0774 :
    rowColumnCheck integerGrams directData pair0609 774 = true :=
  row_decoded_column integerGrams directData pair0609 pair0774 774 pair_query0774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0774 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609 pair0774 9 51 12 48 0 0 0 0 0 pair_query0609.permutations pair_query0774.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0609 pair0774 609 774 89 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0609 pair_query0774 holo_map089 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    48 51 12 2 21 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 48 12 51 85 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 48 9 85 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 12 9 12 2 15 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0609_0827 :
    rowColumnCheck integerGrams directData pair0609 827 = true :=
  row_decoded_column integerGrams directData pair0609 pair0827 827 pair_query0827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609 pair0827 9 51 13 47 0 0 0 0 0 pair_query0609.permutations pair_query0827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0609 pair0827 609 827 89 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0609 pair_query0827 holo_map089 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    47 51 4 1 21 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0848 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 47 13 51 93 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 47 9 93 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3430 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 13 9 4 1 18 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0751 (by decide +kernel) )) scalar065_10)

theorem coefficient_0609_0883 :
    rowColumnCheck integerGrams directData pair0609 883 = true :=
  row_decoded_column integerGrams directData pair0609 pair0883 883 pair_query0883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0883 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0609 pair0883 9 51 14 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0609.permutations
    pair_query0883.permutations (row_hnum_of_cached_queries integerGrams directData pair0609 pair0883 609 883 89 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0609
    pair_query0883 holo_map089 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 50 51 132 2 23 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    50 14 51 221 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0653 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 50 9 221 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3431 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    50 14 9 132 2 15 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3467 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0446 (by decide +kernel) )) scalar056_02)

theorem coefficient_0609_0934 :
    rowColumnCheck integerGrams directData pair0609 934 = true :=
  row_decoded_column integerGrams directData pair0609 pair0934 934 pair_query0934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair0934 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609
    pair0934 9 51 15 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0609.permutations pair_query0934.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0609 pair0934 609 934 89 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0609 pair_query0934 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 49 51 140 2 22 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0618 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 15 51 213 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0652 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 49 9 213 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3432 ordered_query3292
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 15 9 140 2 15 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3466 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447 (by decide +kernel) )) scalar056_06)

theorem coefficient_0609_1868 :
    rowColumnCheck integerGrams directData pair0609 1868 = true :=
  row_decoded_column integerGrams directData pair0609 pair1868 1868 pair_query1868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair1868 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0609
    pair1868 9 51 38 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0609.permutations pair_query1868.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0609 pair1868 609 1868 89 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0609 pair_query1868
    holo_map089 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 63 51 69 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0641 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    63 38 51 28 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0666 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 63 9 28 3 15 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3455
    ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 38 9 69 2 22 11 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3480 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0609_1993 :
    rowColumnCheck integerGrams directData pair0609 1993 = true :=
  row_decoded_column integerGrams directData pair0609 pair1993 1993 pair_query1993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0609 pair1993 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0609 pair1993 9 51 43 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0609.permutations
    pair_query1993.permutations (row_hnum_of_cached_queries integerGrams directData pair0609 pair1993 609 1993 89 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0609
    pair_query1993 holo_map089 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 58 51 13 3 5 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0646 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    58 43 51 84 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0661 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 58 9 84 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3460 ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 58 43 9 13 3 15 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3475 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0610_0048 :
    rowColumnCheck integerGrams directData pair0610 48 = true :=
  row_decoded_column integerGrams directData pair0610 pair0048 48 pair_query0048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0048 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0610 pair0048 9 52 0 48 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0610.permutations
    pair_query0048.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair0048 610 48 25 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query0048 holo_map025 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 48 52 76 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    48 0 52 85 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0651 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 48 9 85 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 0 9 76 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3532 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0610_0113 :
    rowColumnCheck integerGrams directData pair0610 113 = true :=
  row_decoded_column integerGrams directData pair0610 pair0113 113 pair_query0113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0113 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0610 pair0113 9 52 1 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0610.permutations
    pair_query0113.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair0113 610 113 25 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query0113 holo_map025 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 47 52 68 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0604 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    47 1 52 93 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0650 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 47 9 93 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3485
    ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 1 9 68 1 18 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0610_0181 :
    rowColumnCheck integerGrams directData pair0610 181 = true :=
  row_decoded_column integerGrams directData pair0610 pair0181 181 pair_query0181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0610 pair0181 9 52 2 50 0 0 0 0 0 pair_query0610.permutations pair_query0181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0610 pair0181 610 181 25 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0610 pair_query0181 holo_map025 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 50
    52 196 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 50 2 52 221 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0653 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 50 9 221 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 2 9 196 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0610_0244 :
    rowColumnCheck integerGrams directData pair0610 244 = true :=
  row_decoded_column integerGrams directData pair0610 pair0244 244 pair_query0244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0610 pair0244 9 52 3 49 0 0 0 0 0 pair_query0610.permutations pair_query0244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0610 pair0244 610 244 25 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0610 pair_query0244 holo_map025 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 49
    52 204 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 49 3 52 213 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0652 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 49 9 213 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 3 9 204 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_0610_0371 :
    rowColumnCheck integerGrams directData pair0610 371 = true :=
  row_decoded_column integerGrams directData pair0610 pair0371 371 pair_query0371.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0371 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0610 pair0371 9 52 5 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0610.permutations
    pair_query0371.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair0371 610 371 25 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query0371 holo_map025 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 51 52 64 1 21 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0608 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0878 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 51 5 52 89 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0654 ordered_query0387 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 51 9 89 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3489 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 5 9 64 1 28 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3535 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1151 (by decide +kernel) )) scalar063_00)

theorem coefficient_0610_0610 :
    rowColumnCheck integerGrams directData pair0610 610 = true :=
  row_decoded_column integerGrams directData pair0610 pair0610 610 pair_query0610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0610 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0610
    pair0610 9 52 9 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0610.permutations pair_query0610.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0610 pair0610 610 610 25 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0610 pair_query0610 holo_map025 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 52 52 0 0 9 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 9 52 25 2 3 3 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0655 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 52 9 25 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3493 ordered_query3493 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 9 9 0 0 52 9 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3493 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0610_0833 :
    rowColumnCheck integerGrams directData pair0610 833 = true :=
  row_decoded_column integerGrams directData pair0610 pair0833 833 pair_query0833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair0833 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0610 pair0833 9 52 13 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0610.permutations
    pair_query0833.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair0833 610 833 25 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query0833 holo_map025 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 53 52 4 1 21 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0616 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0878 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    53 13 52 29 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0656 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 53 9 29 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3497
    ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 13 9 4 1 28 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3537 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1151
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0610_1040 :
    rowColumnCheck integerGrams directData pair0610 1040 = true :=
  row_decoded_column integerGrams directData pair0610 pair1040 1040 pair_query1040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1040 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0610 pair1040 9 52 17 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0610.permutations
    pair_query1040.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair1040 610 1040 25 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query1040 holo_map025 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 54 52 70 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0620 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    54 17 52 95 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0657 ordered_query1191 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 17 54 9 95 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3501
    ordered_query3627 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 17 9 70 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3538 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0610_1363 :
    rowColumnCheck integerGrams directData pair0610 1363 = true :=
  row_decoded_column integerGrams directData pair0610 pair1363 1363 pair_query1363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1363 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0610 pair1363 9 52 24 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0610.permutations
    pair_query1363.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair1363 610 1363 25 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query1363 holo_map025 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 55 52 102 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0627 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    55 24 52 127 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0658 ordered_query1660 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 24 55 9 127 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3508
    ordered_query3694 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 24 9 102 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3539 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0610_1637 :
    rowColumnCheck integerGrams directData pair0610 1637 = true :=
  row_decoded_column integerGrams directData pair0610 pair1637 1637 pair_query1637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1637 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0610 pair1637 9 52 31 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0610.permutations
    pair_query1637.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair1637 610 1637 25 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query1637 holo_map025 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 56 52 100 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0634 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 56 31 52 125 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0659 ordered_query2129 mixed_map125 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 31 56 9 125 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3515 ordered_query3761 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    56 31 9 100 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3540 ordered_query2086 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0610_1834 :
    rowColumnCheck integerGrams directData pair0610 1834 = true :=
  row_decoded_column integerGrams directData pair0610 pair1834 1834 pair_query1834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1834 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0610 pair1834 9 52 37 58 0 0 0 0 0 pair_query0610.permutations pair_query1834.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0610 pair1834 610 1834 25 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0610 pair_query1834 holo_map025 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    37 58 52 77 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 58 37 52 84 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 58 9 84 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query3895
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58 37 9 77 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3542 ordered_query2488 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0610_1862 :
    rowColumnCheck integerGrams directData pair0610 1862 = true :=
  row_decoded_column integerGrams directData pair0610 pair1862 1862 pair_query1862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1862 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0610 pair1862 9 52 38 57 0 0 0 0 0 pair_query0610.permutations pair_query1862.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0610 pair1862 610 1862 25 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0610 pair_query1862 holo_map025 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    38 57 52 69 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 57 38 52 92 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 57 9 92 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3522 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 38 9 69 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0610_1893 :
    rowColumnCheck integerGrams directData pair0610 1893 = true :=
  row_decoded_column integerGrams directData pair0610 pair1893 1893 pair_query1893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1893 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0610
    pair1893 9 52 39 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0610.permutations pair_query1893.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0610 pair1893 610 1893 25 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0610 pair_query1893 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 60 52 197 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0642 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 60 39 52 220 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0663 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 60 9 220 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3523 ordered_query4029
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 39 9 197 3 15 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3544 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0610_1919 :
    rowColumnCheck integerGrams directData pair0610 1919 = true :=
  row_decoded_column integerGrams directData pair0610 pair1919 1919 pair_query1919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0610 pair1919 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0610 pair1919 9 52 40 59 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0610.permutations
    pair_query1919.permutations (row_hnum_of_cached_queries integerGrams directData pair0610 pair1919 610 1919 25 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0610
    pair_query1919 holo_map025 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 59 52 205 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0643 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    59 40 52 212 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0662 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 59 9 212 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3524 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    59 40 9 205 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3543 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0611_0117 :
    rowColumnCheck integerGrams directData pair0611 117 = true :=
  row_decoded_column integerGrams directData pair0611 pair0117 117 pair_query0117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611 pair0117 9 53 1 51 0 0 0 0 0 pair_query0611.permutations pair_query0117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0611 pair0117 611 117 29 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0611 pair_query0117 holo_map029 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 51
    53 68 1 11 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 51 1 53 89 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0654 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 51 9 89 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 1 9 68 1 38 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1521 (by decide +kernel) )) scalar065_10)

theorem coefficient_0611_0306 :
    rowColumnCheck integerGrams directData pair0611 306 = true :=
  row_decoded_column integerGrams directData pair0611 pair0306 306 pair_query0306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0306 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611 pair0306 9 53 4 48 0 0 0 0 0 pair_query0611.permutations pair_query0306.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0611 pair0306 611 306 29 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0611 pair_query0306 holo_map029 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 48
    53 72 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 48 4 53 85 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 4 48 9 85 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 4 9 72 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0611_0367 :
    rowColumnCheck integerGrams directData pair0611 367 = true :=
  row_decoded_column integerGrams directData pair0611 pair0367 367 pair_query0367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0367 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611 pair0367 9 53 5 47 0 0 0 0 0 pair_query0611.permutations pair_query0367.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0611 pair0367 611 367 29 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0611 pair_query0367 holo_map029 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 47
    53 64 1 21 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0848 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 47 5 53 93 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 5 47 9 93 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3556 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 5 9 64 1 18 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0751 (by decide +kernel) )) scalar065_10)

theorem coefficient_0611_0431 :
    rowColumnCheck integerGrams directData pair0611 431 = true :=
  row_decoded_column integerGrams directData pair0611 pair0431 431 pair_query0431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0431 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611
    pair0431 9 53 6 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0611.permutations pair_query0431.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0611 pair0431 611 431 29 3 5 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0611 pair_query0431 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 50 53 192 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0609 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 6 53 221 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0653 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 50 9 221 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3557 ordered_query3359
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 6 9 192 2 15 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) )) scalar056_06)

theorem coefficient_0611_0490 :
    rowColumnCheck integerGrams directData pair0611 490 = true :=
  row_decoded_column integerGrams directData pair0611 pair0490 490 pair_query0490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0490 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0611 pair0490 9 53 7 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0611.permutations
    pair_query0490.permutations (row_hnum_of_cached_queries integerGrams directData pair0611 pair0490 611 490 29 3 5 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0611
    pair_query0490 holo_map029 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 49 53 200 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0610 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    49 7 53 213 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0652 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 49 9 213 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3558 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    49 7 9 200 2 15 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3600 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0447 (by decide +kernel) )) scalar056_02)

theorem coefficient_0611_0611 :
    rowColumnCheck integerGrams directData pair0611 611 = true :=
  row_decoded_column integerGrams directData pair0611 pair0611 611 pair_query0611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0611 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611
    pair0611 9 53 9 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0611.permutations pair_query0611.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0611 pair0611 611 611 29 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0611 pair_query0611 holo_map029 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 53 53 0 0 9 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 9 53 29 3 5 5 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0656 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 53 9 29 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3560 ordered_query3560 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 9 9 0 0 53 9 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3560 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0611_0832 :
    rowColumnCheck integerGrams directData pair0611 832 = true :=
  row_decoded_column integerGrams directData pair0611 pair0832 832 pair_query0832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair0832 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611
    pair0832 9 53 13 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0611.permutations pair_query0832.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0611 pair0832 611 832 29 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0611 pair_query0832 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 52 53 4 1 21 28 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0616 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0868 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 13 53 25 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0655 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 52 9 25 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3564 ordered_query3493 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 13 9 4 1 38 31 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1551 (by decide +kernel) )) scalar036_01)

theorem coefficient_0611_1866 :
    rowColumnCheck integerGrams directData pair0611 1866 = true :=
  row_decoded_column integerGrams directData pair0611 pair1866 1866 pair_query1866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair1866 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0611 pair1866 9 53 38 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0611.permutations
    pair_query1866.permutations (row_hnum_of_cached_queries integerGrams directData pair0611 pair1866 611 1866 29 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0611
    pair_query1866 holo_map029 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 61 53 69 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0641 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    61 38 53 88 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0664 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 61 9 88 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3589 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    61 38 9 69 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3612 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0655 (by decide +kernel) )) scalar056_02)

theorem coefficient_0611_1944 :
    rowColumnCheck integerGrams directData pair0611 1944 = true :=
  row_decoded_column integerGrams directData pair0611 pair1944 1944 pair_query1944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0611 pair1944 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0611
    pair1944 9 53 41 58 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0611.permutations pair_query1944.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0611 pair1944 611 1944 29 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0611 pair_query1944 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 58 53 73 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0644 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 41 53 84 2 2 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0661 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 58 9 84 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3592
    ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 58 41 9 73 3 15 13 18
    1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3609 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0612_0612 :
    rowColumnCheck integerGrams directData pair0612 612 = true :=
  row_decoded_column integerGrams directData pair0612 pair0612 612 pair_query0612.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0612 pair0612 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0612
    pair0612 9 54 9 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0612.permutations pair_query0612.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0612 pair0612 612 612 95 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0612 pair_query0612 holo_map095 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 54 54 0 0 9 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 54 9 54 95 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0657 ordered_query0657 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 9 54 9 95 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3627 ordered_query3627 mixed_map095
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 9 9 0 0 54 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3627 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0612_1038 :
    rowColumnCheck integerGrams directData pair0612 1038 = true :=
  row_decoded_column integerGrams directData pair0612 pair1038 1038 pair_query1038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0612 pair1038 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0612
    pair1038 9 54 17 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0612.permutations pair_query1038.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0612 pair1038 612 1038 95 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0612 pair_query1038 holo_map095
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 52 54 70 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0620 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 17 54 25 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0655 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 52 9 25 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3635 ordered_query3493 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 17 9 70 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3670 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0612_1224 :
    rowColumnCheck integerGrams directData pair0612 1224 = true :=
  row_decoded_column integerGrams directData pair0612 pair1224 1224 pair_query1224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0612 pair1224 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0612
    pair1224 9 54 21 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0612.permutations pair_query1224.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0612 pair1224 612 1224 95 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0612 pair_query1224 holo_map095
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 48 54 10 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0624 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 21 54 85 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0651 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 48 9 85 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3639 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 21 9 10 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3666 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0613_0613 :
    rowColumnCheck integerGrams directData pair0613 613 = true :=
  row_decoded_column integerGrams directData pair0613 pair0613 613 pair_query0613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0613 pair0613 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0613
    pair0613 9 55 9 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0613.permutations pair_query0613.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0613 pair0613 613 613 127 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0613 pair_query0613 holo_map127 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 55 55 0 0 9 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0658 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 55 9 55 127 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0658 ordered_query0658 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 9 55 9 127 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3694 ordered_query3694 mixed_map127
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 9 9 0 0 55 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3694 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0613_1360 :
    rowColumnCheck integerGrams directData pair0613 1360 = true :=
  row_decoded_column integerGrams directData pair0613 pair1360 1360 pair_query1360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0613 pair1360 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0613
    pair1360 9 55 24 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0613.permutations pair_query1360.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0613 pair1360 613 1360 127 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0613 pair_query1360 holo_map127
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 52 55 102 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0627 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 24 55 25 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0655 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 52 9 25 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3709 ordered_query3493 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 24 9 102 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3737 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0613_1518 :
    rowColumnCheck integerGrams directData pair0613 1518 = true :=
  row_decoded_column integerGrams directData pair0613 pair1518 1518 pair_query1518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0613 pair1518 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0613
    pair1518 9 55 28 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0613.permutations pair_query1518.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0613 pair1518 613 1518 127 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0613 pair_query1518 holo_map127
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 48 55 42 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0631 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48 28 55 85 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0651 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 48 9 85 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3713 ordered_query3225 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 28 9 42 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3733 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0614_0614 :
    rowColumnCheck integerGrams directData pair0614 614 = true :=
  row_decoded_column integerGrams directData pair0614 pair0614 614 pair_query0614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0614 pair0614 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0614
    pair0614 9 56 9 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0614.permutations pair_query0614.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0614 pair0614 614 614 125 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0614 pair_query0614 holo_map125 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 56 56 0 0 9 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 56 9 56 125 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0659 ordered_query0659 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 9 56 9 125 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3761 ordered_query3761 mixed_map125
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 9 9 0 0 56 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3761 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0614_1633 :
    rowColumnCheck integerGrams directData pair0614 1633 = true :=
  row_decoded_column integerGrams directData pair0614 pair1633 1633 pair_query1633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0614 pair1633 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0614
    pair1633 9 56 31 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0614.permutations pair_query1633.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0614 pair1633 614 1633 125 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0614 pair_query1633 holo_map125
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 52 56 100 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0634 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52
    31 56 25 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0655 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 52 9 25 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3783
    ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52 31 9 100 2 15 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3804 ordered_query2086 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0614_1763 :
    rowColumnCheck integerGrams directData pair0614 1763 = true :=
  row_decoded_column integerGrams directData pair0614 pair1763 1763 pair_query1763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0614 pair1763 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0614
    pair1763 9 56 35 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0614.permutations pair_query1763.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0614 pair1763 614 1763 125 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0614 pair_query1763 holo_map125
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 48 56 40 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0638 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 48
    35 56 85 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0651 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 48 9 85 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3787
    ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 48 35 9 40 2 15 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3800 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0615_0128 :
    rowColumnCheck integerGrams directData pair0615 128 = true :=
  row_decoded_column integerGrams directData pair0615 pair0128 128 pair_query0128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0128 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615
    pair0128 9 57 1 62 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0615.permutations pair_query0128.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0615 pair0128 615 128 92 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0615 pair_query0128 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 62 57 68 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0604 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 1 57 24 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0665 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 62 9 24 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3820
    ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 1 9 68 1 9 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0361
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0615_0383 :
    rowColumnCheck integerGrams directData pair0615 383 = true :=
  row_decoded_column integerGrams directData pair0615 pair0383 383 pair_query0383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0383 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615 pair0383 9 57 5 63 0 0 0 0 0 pair_query0615.permutations pair_query0383.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0615 pair0383 615 383 92 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0615 pair_query0383 holo_map092 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5
    63 57 64 1 21 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0859 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 63 5 57 28 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0666 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 63 9 28 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3824 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 5 9 64 1 9 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0391 (by decide +kernel) )) scalar065_10)

theorem coefficient_0615_0558 :
    rowColumnCheck integerGrams directData pair0615 558 = true :=
  row_decoded_column integerGrams directData pair0615 pair0558 558 pair_query0558.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0558 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615
    pair0558 9 57 8 58 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0615.permutations pair_query0558.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0615 pair0558 615 558 92 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0615 pair_query0558 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 58 57 8 1 12 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0611 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 8 57 84 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0661 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 58 9 84 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3827
    ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 8 9 8 1 9 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0362 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0615_0615 :
    rowColumnCheck integerGrams directData pair0615 615 = true :=
  row_decoded_column integerGrams directData pair0615 pair0615 615 pair_query0615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0615 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0615 pair0615 9 57 9 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0615.permutations
    pair_query0615.permutations (row_hnum_of_cached_queries integerGrams directData pair0615 pair0615 615 615 92 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0615
    pair_query0615 holo_map092 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 57 57 0 0 9 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0612 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0660 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 57 9 57 92 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0660 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 9 57 9 92 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3828 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 9 9 0 0 57 9 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3828 (by decide +kernel) )) scalar036_03)

theorem coefficient_0615_0675 :
    rowColumnCheck integerGrams directData pair0615 675 = true :=
  row_decoded_column integerGrams directData pair0615 pair0675 675 pair_query0675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0675 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615 pair0675 9 57 10 60 0 0 0 0 0 pair_query0615.permutations pair_query0675.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0615 pair0675 615 675 92 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0615 pair_query0675 holo_map092 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 60
    57 128 1 32 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1299 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 60 10 57 220 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0663 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 10 60 9 220 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3829 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 10 9 128 1 9 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0615_0730 :
    rowColumnCheck integerGrams directData pair0615 730 = true :=
  row_decoded_column integerGrams directData pair0615 pair0730 730 pair_query0730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0730 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615 pair0730 9 57 11 59 0 0 0 0 0 pair_query0615.permutations pair_query0730.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0615 pair0730 615 730 92 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0615 pair_query0730 holo_map092 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 59
    57 136 1 22 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0899 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 59 11 57 212 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0662 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 59 9 212 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 11 9 136 1 9 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0392 (by decide +kernel) )) scalar065_10)

theorem coefficient_0615_0841 :
    rowColumnCheck integerGrams directData pair0615 841 = true :=
  row_decoded_column integerGrams directData pair0615 pair0841 841 pair_query0841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair0841 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615 pair0841 9 57 13 61 0 0 0 0 0 pair_query0615.permutations pair_query0841.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0615 pair0841 615 841 92 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0615 pair_query0841 holo_map092 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    61 57 4 1 21 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0859 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 61 13 57 88 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0664 ordered_query0928 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0092
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 13 61 9 88 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3832 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 13 9 4 1 9 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0391 (by decide +kernel) )) scalar065_10)

theorem coefficient_0615_1857 :
    rowColumnCheck integerGrams directData pair0615 1857 = true :=
  row_decoded_column integerGrams directData pair0615 pair1857 1857 pair_query1857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair1857 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615 pair1857 9 57 38 52 0 0 0 0 0 pair_query0615.permutations pair_query1857.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0615 pair1857 615 1857 92 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0615 pair_query1857 holo_map092 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38
    52 57 69 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 52 38 57 25 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0655 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 52 9 25 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3857 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 38 9 69 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3871 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0615_1959 :
    rowColumnCheck integerGrams directData pair0615 1959 = true :=
  row_decoded_column integerGrams directData pair0615 pair1959 1959 pair_query1959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0615 pair1959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0615 pair1959 9 57 42 48 0 0 0 0 0 pair_query0615.permutations pair_query1959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0615 pair1959 615 1959 92 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0615 pair_query1959 holo_map092 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42
    48 57 9 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0645 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 48 42 57 85 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 48 9 85 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3861 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 42 9 9 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3867 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0616_0062 :
    rowColumnCheck integerGrams directData pair0616 62 = true :=
  row_decoded_column integerGrams directData pair0616 pair0062 62 pair_query0062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0062 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0616 pair0062 9 58 0 62 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0616.permutations
    pair_query0062.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair0062 616 62 84 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query0062 holo_map084 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 62 58 76 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    62 0 58 24 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0665 ordered_query0058 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 62 9 24 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3886 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 62 0 9 76 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3948 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0616_0321 :
    rowColumnCheck integerGrams directData pair0616 321 = true :=
  row_decoded_column integerGrams directData pair0616 pair0321 321 pair_query0321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0616 pair0321 9 58 4 63 0 0 0 0 0 pair_query0616.permutations pair_query0321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0616 pair0321 616 321 84 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0616 pair_query0321 holo_map084 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4
    63 58 72 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 63 4 58 28 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0666 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 63 9 28 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 4 9 72 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3949 ordered_query0277 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0616_0557 :
    rowColumnCheck integerGrams directData pair0616 557 = true :=
  row_decoded_column integerGrams directData pair0616 pair0557 557 pair_query0557.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0557 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0616 pair0557 9 58 8 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0616.permutations
    pair_query0557.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair0557 616 557 84 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query0557 holo_map084 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 57 58 8 1 12 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0611 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    57 8 58 92 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0660 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8 57 9 92 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3894
    ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 8 9 8 1 19 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0762
    (by decide +kernel) )) scalar063_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
