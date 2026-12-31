/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch005.coefficient_0931_1693
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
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

theorem coefficient_0931_1693 :
    rowColumnCheck integerGrams directData pair0931 1693 = true :=
  row_decoded_column integerGrams directData pair0931 pair1693 1693 pair_query1693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0931 pair1693 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0931
    pair1693 15 46 33 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0931.permutations pair_query1693.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0931 pair1693 931 1693 225 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0931 pair_query1693 holo_map225
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 43 46 96 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1038 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43
    33 46 129 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1048 ordered_query2257 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 33 43 15 129 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3115
    ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 33 15 96 2 14 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3125 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0931_1786 :
    rowColumnCheck integerGrams directData pair0931 1786 = true :=
  row_decoded_column integerGrams directData pair0931 pair1786 1786 pair_query1786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0931 pair1786 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0931
    pair1786 15 46 36 40 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0931.permutations pair_query1786.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0931 pair1786 931 1786 225 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0931 pair_query1786 holo_map225
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 40 46 160 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1041 ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40
    36 46 65 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1045 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 40 15 65 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3118
    ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 40 36 15 160 2 14 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3122 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0932_0248 :
    rowColumnCheck integerGrams directData pair0932 248 = true :=
  row_decoded_column integerGrams directData pair0932 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0248 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932
    pair0248 15 47 3 53 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0932.permutations pair_query0248.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0932 pair0248 932 248 209 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0248 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 53 47 64 1 13 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1008 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 3 47 145 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1058 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 3 53 15 145 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3152 ordered_query3566 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 3 15 64 1 8 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0323 (by decide +kernel) )) scalar036_02)

theorem coefficient_0932_0493 :
    rowColumnCheck integerGrams directData pair0932 493 = true :=
  row_decoded_column integerGrams directData pair0932 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0493 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932 pair0493 15 47 7 52 0 0 0 0 0 pair_query0932.permutations pair_query0493.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0932 pair0493 932 493 209 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0493 holo_map209 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7
    52 47 68 1 33 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1338 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 52 7 47 149 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1057 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 52 15 149 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 7 15 68 1 8 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0343 (by decide +kernel) )) scalar065_10)

theorem coefficient_0932_0722 :
    rowColumnCheck integerGrams directData pair0932 722 = true :=
  row_decoded_column integerGrams directData pair0932 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0722 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932 pair0722 15 47 11 51 0 0 0 0 0 pair_query0932.permutations pair_query0722.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0932 pair0722 932 722 209 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0722 holo_map209 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 51 47 4 1 33 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1338 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 51 11 47 213 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1056 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 51 15 213 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 11 15 4 1 8 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0343 (by decide +kernel) )) scalar065_10)

theorem coefficient_0932_0776 :
    rowColumnCheck integerGrams directData pair0932 776 = true :=
  row_decoded_column integerGrams directData pair0932 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0776 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932
    pair0776 15 47 12 50 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0932.permutations pair_query0776.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0932 pair0776 932 776 209 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0776 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 50 47 128 1 13 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1017 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 12 47 81 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1055 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 12 50 15 81 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3161 ordered_query3365 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 12 15 128 1 8 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0323 (by decide +kernel) )) scalar036_02)

theorem coefficient_0932_0829 :
    rowColumnCheck integerGrams directData pair0932 829 = true :=
  row_decoded_column integerGrams directData pair0932 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0829 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932 pair0829 15 47 13 49 0 0 0 0 0 pair_query0932.permutations pair_query0829.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0932 pair0829 932 829 209 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0829 holo_map209 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 49 47 136 1 33 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1338 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 49 13 47 89 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1054 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 49 15 89 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 13 15 136 1 8 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0343 (by decide +kernel) )) scalar065_10)

theorem coefficient_0932_0881 :
    rowColumnCheck integerGrams directData pair0932 881 = true :=
  row_decoded_column integerGrams directData pair0932 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0881 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932 pair0881 15 47 14 48 0 0 0 0 0 pair_query0932.permutations pair_query0881.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0932 pair0881 932 881 209 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0881 holo_map209 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 48 47 8 1 33 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1338 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 48 14 47 217 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1053 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 48 15 217 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 14 15 8 1 8 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0343 (by decide +kernel) )) scalar065_10)

theorem coefficient_0932_0932 :
    rowColumnCheck integerGrams directData pair0932 932 = true :=
  row_decoded_column integerGrams directData pair0932 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0932 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0932 pair0932 15 47 15 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0932.permutations
    pair_query0932.permutations (row_hnum_of_cached_queries integerGrams directData pair0932 pair0932 932 932 209 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0932
    pair_query0932 holo_map209 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 47 47 0 0 15 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1020 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1052 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 47 15 47 209 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1052 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 47 15 209 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3164 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 15 15 0 0 47 15 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3164 (by decide +kernel) )) scalar036_03)

theorem coefficient_0932_1923 :
    rowColumnCheck integerGrams directData pair0932 1923 = true :=
  row_decoded_column integerGrams directData pair0932 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair1923 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932 pair1923 15 47 40 63 0 0 0 0 0 pair_query0932.permutations pair_query1923.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0932 pair1923 932 1923 209 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0932 pair_query1923 holo_map209 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    40 63 47 65 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 63 40 47 144 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 63 15 144 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 40 15 65 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3212 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0932_1995 :
    rowColumnCheck integerGrams directData pair0932 1995 = true :=
  row_decoded_column integerGrams directData pair0932 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair1995 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0932 pair1995 15 47 43 60 0 0 0 0 0 pair_query0932.permutations pair_query1995.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0932 pair1995 932 1995 209 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0932 pair_query1995 holo_map209 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    43 60 47 129 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 43 47 80 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 60 15 80 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 43 15 129 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3209 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0933_0184 :
    rowColumnCheck integerGrams directData pair0933 184 = true :=
  row_decoded_column integerGrams directData pair0933 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933 pair0184 15 48 2 53 0 0 0 0 0 pair_query0933.permutations pair_query0184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0933 pair0184 933 184 217 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0933 pair_query0184 holo_map217 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2
    53 48 72 2 19 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 53 2 48 145 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query0182 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 53 15 145 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 2 15 72 2 6 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0933_0433 :
    rowColumnCheck integerGrams directData pair0933 433 = true :=
  row_decoded_column integerGrams directData pair0933 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0433 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933
    pair0433 15 48 6 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0933.permutations pair_query0433.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0933 pair0433 933 433 217 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0933 pair_query0433
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 52 48 76 2 27 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    52 6 48 149 3 6 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1057 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 52 15 149 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3222
    ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 6 15 76 2 6 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0933_0666 :
    rowColumnCheck integerGrams directData pair0933 666 = true :=
  row_decoded_column integerGrams directData pair0933 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0666 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0933 pair0666 15 48 10 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0933.permutations
    pair_query0666.permutations (row_hnum_of_cached_queries integerGrams directData pair0933 pair0666 933 666 217 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0933
    pair_query0666 holo_map217 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 51 48 12 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    51 10 48 213 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1056 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 51 15 213 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3226 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    51 10 15 12 2 6 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3267 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0190 (by decide +kernel) )) scalar056_02)

theorem coefficient_0933_0775 :
    rowColumnCheck integerGrams directData pair0933 775 = true :=
  row_decoded_column integerGrams directData pair0933 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0775 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933 pair0775 15 48 12 49 0 0 0 0 0 pair_query0933.permutations pair_query0775.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0933 pair0775 933 775 217 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0933 pair_query0775 holo_map217 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    12 49 48 128 1 13 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 49 12 48 89 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1054 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 12 49 15 89 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 12 15 128 1 38 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1523 (by decide +kernel) )) scalar065_10)

theorem coefficient_0933_0830 :
    rowColumnCheck integerGrams directData pair0933 830 = true :=
  row_decoded_column integerGrams directData pair0933 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0830 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933
    pair0830 15 48 13 50 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0933.permutations pair_query0830.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0933 pair0830 933 830 217 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0933 pair_query0830
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 50 48 136 1 33 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1018 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    50 13 48 81 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1055 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 50 15 81 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3229
    ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 13 15 136 1 28 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1143
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0933_0880 :
    rowColumnCheck integerGrams directData pair0933 880 = true :=
  row_decoded_column integerGrams directData pair0933 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933 pair0880 15 48 14 47 0 0 0 0 0 pair_query0933.permutations pair_query0880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0933 pair0880 933 880 217 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0933 pair_query0880 holo_map217 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 47 48 8 1 33 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 47 14 48 209 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 47 15 209 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3230 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 14 15 8 1 18 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0743 (by decide +kernel) )) scalar065_10)

theorem coefficient_0933_0933 :
    rowColumnCheck integerGrams directData pair0933 933 = true :=
  row_decoded_column integerGrams directData pair0933 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair0933 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933
    pair0933 15 48 15 48 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0933.permutations pair_query0933.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0933 pair0933 933 933 217 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0933 pair_query0933 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 48 48 0 0 15 48 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48
    15 48 217 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1053 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 48 15 217 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3231
    ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 15 15 0 0 48 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3264 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3231 (by decide +kernel) )) scalar056_13)

theorem coefficient_0933_1896 :
    rowColumnCheck integerGrams directData pair0933 1896 = true :=
  row_decoded_column integerGrams directData pair0933 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair1896 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0933
    pair1896 15 48 39 63 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0933.permutations pair_query1896.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0933 pair1896 933 1896 217 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0933 pair_query1896
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 63 48 73 3 4 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1044 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    63 39 48 144 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1068 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 63 15 144 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3255 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 63 39 15 73 3 14 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3279 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_0933_1994 :
    rowColumnCheck integerGrams directData pair0933 1994 = true :=
  row_decoded_column integerGrams directData pair0933 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0933 pair1994 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0933 pair1994 15 48 43 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0933.permutations
    pair_query1994.permutations (row_hnum_of_cached_queries integerGrams directData pair0933 pair1994 933 1994 217 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0933
    pair_query1994 holo_map217 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 59 48 129 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1048 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    59 43 48 88 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1064 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 59 15 88 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3259
    ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 59 43 15 129 2 23 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3275 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0934_0119 :
    rowColumnCheck integerGrams directData pair0934 119 = true :=
  row_decoded_column integerGrams directData pair0934 pair0119 119 pair_query0119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934 pair0119 15 49 1 53 0 0 0 0 0 pair_query0934.permutations pair_query0119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0934 pair0119 934 119 89 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0934 pair_query0119 holo_map089 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 53
    49 200 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 53 1 49 145 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query0116 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 1 53 15 145 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 1 15 200 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0934_0372 :
    rowColumnCheck integerGrams directData pair0934 372 = true :=
  row_decoded_column integerGrams directData pair0934 pair0372 372 pair_query0372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0372 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0934 pair0372 15 49 5 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0934.permutations
    pair_query0372.permutations (row_hnum_of_cached_queries integerGrams directData pair0934 pair0372 934 372 89 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0934
    pair_query0372 holo_map089 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 52 49 204 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    52 5 49 149 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1057 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 52 15 149 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3288
    ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 5 15 204 2 6 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3335 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0934_0609 :
    rowColumnCheck integerGrams directData pair0934 609 = true :=
  row_decoded_column integerGrams directData pair0934 pair0609 609 pair_query0609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0609 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934
    pair0609 15 49 9 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0934.permutations pair_query0609.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0934 pair0609 934 609 89 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0934 pair_query0609 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 51 49 140 2 27 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1014 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 9 49 213 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1056 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 51 15 213 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3292 ordered_query3432
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 9 15 140 2 6 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) )) scalar056_06)

theorem coefficient_0934_0774 :
    rowColumnCheck integerGrams directData pair0934 774 = true :=
  row_decoded_column integerGrams directData pair0934 pair0774 774 pair_query0774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0774 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934 pair0774 15 49 12 48 0 0 0 0 0 pair_query0934.permutations pair_query0774.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0934 pair0774 934 774 89 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0934 pair_query0774 holo_map089 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 48
    49 128 1 13 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 48 12 49 217 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1053 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 12 48 15 217 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3295 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 12 15 128 1 28 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1123 (by decide +kernel) )) scalar065_10)

theorem coefficient_0934_0827 :
    rowColumnCheck integerGrams directData pair0934 827 = true :=
  row_decoded_column integerGrams directData pair0934 pair0827 827 pair_query0827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934 pair0827 15 49 13 47 0 0 0 0 0 pair_query0934.permutations pair_query0827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0934 pair0827 934 827 89 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0934 pair_query0827 holo_map089 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 47
    49 136 1 33 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 47 13 49 209 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 47 15 209 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3296 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 13 15 136 1 18 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0743 (by decide +kernel) )) scalar065_10)

theorem coefficient_0934_0883 :
    rowColumnCheck integerGrams directData pair0934 883 = true :=
  row_decoded_column integerGrams directData pair0934 pair0883 883 pair_query0883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0883 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934
    pair0883 15 49 14 50 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0934.permutations pair_query0883.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0934 pair0883 934 883 89 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0934 pair_query0883 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 50 49 8 1 33 38 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1019 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 14 49 81 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1055 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 50 15 81 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3297 ordered_query3365 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 14 15 8 1 28 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1143 (by decide +kernel) )) scalar036_01)

theorem coefficient_0934_0934 :
    rowColumnCheck integerGrams directData pair0934 934 = true :=
  row_decoded_column integerGrams directData pair0934 pair0934 934 pair_query0934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair0934 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934
    pair0934 15 49 15 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0934.permutations pair_query0934.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0934 pair0934 934 934 89 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0934 pair_query0934 holo_map089 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 49 49 0 0 15 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 15 49 89 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1054 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 49 15 89 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3298 ordered_query3298 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 15 15 0 0 49 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3298 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0934_1868 :
    rowColumnCheck integerGrams directData pair0934 1868 = true :=
  row_decoded_column integerGrams directData pair0934 pair1868 1868 pair_query1868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair1868 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0934 pair1868 15 49 38 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0934.permutations
    pair_query1868.permutations (row_hnum_of_cached_queries integerGrams directData pair0934 pair1868 934 1868 89 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0934
    pair_query1868 holo_map089 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 63 49 201 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1043 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    63 38 49 144 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1068 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 63 15 144 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3321 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 63 38 15 201 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3346 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0934_1993 :
    rowColumnCheck integerGrams directData pair0934 1993 = true :=
  row_decoded_column integerGrams directData pair0934 pair1993 1993 pair_query1993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0934 pair1993 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0934
    pair1993 15 49 43 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0934.permutations pair_query1993.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0934 pair1993 934 1993 89 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0934 pair_query1993 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 58 49 129 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1048 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 43 49 216 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1063 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 58 15 216 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3326 ordered_query3901
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 43 15 129 2 22 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3341 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0935_0053 :
    rowColumnCheck integerGrams directData pair0935 53 = true :=
  row_decoded_column integerGrams directData pair0935 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0053 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0935 pair0053 15 50 0 53 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0935.permutations
    pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair0053 935 53 81 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 53 50 192 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    53 0 50 145 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1058 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 53 15 145 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3350
    ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 0 15 192 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3403 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0935_0310 :
    rowColumnCheck integerGrams directData pair0935 310 = true :=
  row_decoded_column integerGrams directData pair0935 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0935 pair0310 15 50 4 52 0 0 0 0 0 pair_query0935.permutations pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0935 pair0310 935 310 81 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0935 pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4
    52 50 196 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 52 4 50 149 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1057 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 4 52 15 149 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3354 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 4 15 196 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_0935_0551 :
    rowColumnCheck integerGrams directData pair0935 551 = true :=
  row_decoded_column integerGrams directData pair0935 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0551 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0935 pair0551 15 50 8 51 0 0 0 0 0 pair_query0935.permutations pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0935 pair0551 935 551 81 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0935 pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    51 50 132 2 25 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 51 8 50 213 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1056 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 8 51 15 213 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3358 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 8 15 132 2 6 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_0935_0773 :
    rowColumnCheck integerGrams directData pair0935 773 = true :=
  row_decoded_column integerGrams directData pair0935 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0773 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0935 pair0773 15 50 12 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0935.permutations
    pair_query0773.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair0773 935 773 81 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query0773 holo_map081 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 47 50 128 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    47 12 50 209 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1052 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 47 15 209 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3362
    ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 12 15 128 1 18 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0723
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0935_0828 :
    rowColumnCheck integerGrams directData pair0935 828 = true :=
  row_decoded_column integerGrams directData pair0935 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0828 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0935 pair0828 15 50 13 48 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0935.permutations
    pair_query0828.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair0828 935 828 81 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query0828 holo_map081 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 48 50 136 1 33 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1018 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 48 13 50 217 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1053 ordered_query0921 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 48 15 217 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3363 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 48 13 15 136 1 38 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3398 ordered_query0886 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1543 (by decide +kernel) )) scalar063_00)

theorem coefficient_0935_0882 :
    rowColumnCheck integerGrams directData pair0935 882 = true :=
  row_decoded_column integerGrams directData pair0935 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0882 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0935 pair0882 15 50 14 49 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0935.permutations
    pair_query0882.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair0882 935 882 81 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query0882 holo_map081 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 49 50 8 1 33 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1019 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    49 14 50 89 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1054 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 49 15 89 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3364
    ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 14 15 8 1 38 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3399 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1543
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0935_0935 :
    rowColumnCheck integerGrams directData pair0935 935 = true :=
  row_decoded_column integerGrams directData pair0935 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair0935 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0935
    pair0935 15 50 15 50 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0935.permutations pair_query0935.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0935 pair0935 935 935 81 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0935 pair_query0935 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 50 50 0 0 15 50 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 15 50 81 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1055 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 50 15 81 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3365 ordered_query3365
    mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 15 15 0 0 50 15 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3400 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3365 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0935_1275 :
    rowColumnCheck integerGrams directData pair0935 1275 = true :=
  row_decoded_column integerGrams directData pair0935 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1275 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0935 pair1275 15 50 22 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0935.permutations
    pair_query1275.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair1275 935 1275 81 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query1275 holo_map081 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 54 50 130 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1027 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    54 22 50 211 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1059 ordered_query1524 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 22 54 15 211 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3372
    ordered_query3633 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 22 15 130 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3404 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0935_1563 :
    rowColumnCheck integerGrams directData pair0935 1563 = true :=
  row_decoded_column integerGrams directData pair0935 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1563 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0935 pair1563 15 50 29 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0935.permutations
    pair_query1563.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair1563 935 1563 81 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query1563 holo_map081 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 55 50 162 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1034 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    55 29 50 243 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1060 ordered_query1993 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 29 55 15 243 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3379
    ordered_query3700 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 29 15 162 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3405 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0935_1802 :
    rowColumnCheck integerGrams directData pair0935 1802 = true :=
  row_decoded_column integerGrams directData pair0935 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1802 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0935 pair1802 15 50 36 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0935.permutations
    pair_query1802.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair1802 935 1802 81 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query1802 holo_map081 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 56 50 160 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1041 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 56 36 50 241 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1061 ordered_query2462 mixed_map241 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 36 56 15 241 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3386 ordered_query3767 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    56 36 15 160 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3406 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0935_1839 :
    rowColumnCheck integerGrams directData pair0935 1839 = true :=
  row_decoded_column integerGrams directData pair0935 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0935 pair1839 15 50 37 63 0 0 0 0 0 pair_query0935.permutations pair_query1839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0935 pair1839 935 1839 81 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0935 pair_query1839 holo_map081 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    37 63 50 193 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 63 37 50 144 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query2529 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 63 15 144 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3387 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 37 15 193 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3413 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0935_1948 :
    rowColumnCheck integerGrams directData pair0935 1948 = true :=
  row_decoded_column integerGrams directData pair0935 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1948 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0935
    pair1948 15 50 41 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0935.permutations pair_query1948.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0935 pair1948 935 1948 81 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0935 pair_query1948 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 62 50 197 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1046 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 41 50 148 3 6 17 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1067 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 41 62 15 148 3 14 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3391 ordered_query4169
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 41 15 197 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3412 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0935_1972 :
    rowColumnCheck integerGrams directData pair0935 1972 = true :=
  row_decoded_column integerGrams directData pair0935 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1972 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0935 pair1972 15 50 42 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0935.permutations
    pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData pair0935 pair1972 935 1972 81 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0935
    pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 61 50 133 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1047 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    61 42 50 212 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1066 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 61 15 212 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3392 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    61 42 15 133 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3411 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0935_1992 :
    rowColumnCheck integerGrams directData pair0935 1992 = true :=
  row_decoded_column integerGrams directData pair0935 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0935 pair1992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0935 pair1992 15 50 43 57 0 0 0 0 0 pair_query0935.permutations pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0935 pair1992 935 1992 81 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0935 pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    43 57 50 129 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 43 50 208 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 57 15 208 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3393 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 43 15 129 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3407 ordered_query2896 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0936_0247 :
    rowColumnCheck integerGrams directData pair0936 247 = true :=
  row_decoded_column integerGrams directData pair0936 pair0247 247 pair_query0247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936 pair0247 15 51 3 52 0 0 0 0 0 pair_query0936.permutations pair_query0247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0936 pair0247 936 247 213 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0936 pair_query0247 holo_map213 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3
    52 51 64 1 13 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 52 3 51 149 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1057 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 52 15 149 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 3 15 64 1 38 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1523 (by decide +kernel) )) scalar065_10)

theorem coefficient_0936_0494 :
    rowColumnCheck integerGrams directData pair0936 494 = true :=
  row_decoded_column integerGrams directData pair0936 pair0494 494 pair_query0494.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0494 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936
    pair0494 15 51 7 53 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0936.permutations pair_query0494.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0936 pair0494 936 494 213 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0936 pair_query0494
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 53 51 68 1 33 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1012 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    53 7 51 145 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1058 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 53 15 145 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3424
    ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 7 15 68 1 28 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1143
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0936_0550 :
    rowColumnCheck integerGrams directData pair0936 550 = true :=
  row_decoded_column integerGrams directData pair0936 pair0550 550 pair_query0550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0550 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936 pair0550 15 51 8 50 0 0 0 0 0 pair_query0936.permutations pair_query0550.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0936 pair0550 936 550 213 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0936 pair_query0550 holo_map213 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    50 51 132 2 25 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 50 8 51 81 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 50 15 81 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 8 15 132 2 15 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0936_0607 :
    rowColumnCheck integerGrams directData pair0936 607 = true :=
  row_decoded_column integerGrams directData pair0936 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0607 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936
    pair0607 15 51 9 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0936.permutations pair_query0607.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0936 pair0607 936 607 213 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0936 pair_query0607
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 49 51 140 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    49 9 51 89 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1054 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 49 15 89 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3426
    ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 9 15 140 2 15 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0936_0663 :
    rowColumnCheck integerGrams directData pair0936 663 = true :=
  row_decoded_column integerGrams directData pair0936 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0663 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0936 pair0663 15 51 10 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0936.permutations
    pair_query0663.permutations (row_hnum_of_cached_queries integerGrams directData pair0936 pair0663 936 663 213 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0936
    pair_query0663 holo_map213 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 48 51 12 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    48 10 51 217 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1053 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 48 15 217 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3427 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    48 10 15 12 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3465 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0442 (by decide +kernel) )) scalar056_02)

theorem coefficient_0936_0718 :
    rowColumnCheck integerGrams directData pair0936 718 = true :=
  row_decoded_column integerGrams directData pair0936 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936 pair0718 15 51 11 47 0 0 0 0 0 pair_query0936.permutations pair_query0718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0936 pair0718 936 718 213 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0936 pair_query0718 holo_map213 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 47 51 4 1 33 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 47 11 51 209 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 47 15 209 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3428 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 11 15 4 1 18 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0743 (by decide +kernel) )) scalar065_10)

theorem coefficient_0936_0936 :
    rowColumnCheck integerGrams directData pair0936 936 = true :=
  row_decoded_column integerGrams directData pair0936 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair0936 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936
    pair0936 15 51 15 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0936.permutations pair_query0936.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0936 pair0936 936 936 213 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0936 pair_query0936 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 51 51 0 0 15 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51
    15 51 213 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1056 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 51 15 213 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3432
    ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 15 15 0 0 51 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3432 (by decide +kernel) )) scalar056_13)

theorem coefficient_0936_1922 :
    rowColumnCheck integerGrams directData pair0936 1922 = true :=
  row_decoded_column integerGrams directData pair0936 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair1922 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0936 pair1922 15 51 40 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0936.permutations
    pair_query1922.permutations (row_hnum_of_cached_queries integerGrams directData pair0936 pair1922 936 1922 213 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0936
    pair_query1922 holo_map213 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 62 51 65 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1045 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    62 40 51 148 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1067 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 62 15 148 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3457
    ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 40 15 65 2 23 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3479 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0936_1971 :
    rowColumnCheck integerGrams directData pair0936 1971 = true :=
  row_decoded_column integerGrams directData pair0936 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0936 pair1971 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0936
    pair1971 15 51 42 60 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0936.permutations pair_query1971.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0936 pair1971 936 1971 213 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0936 pair_query1971
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 60 51 133 3 6 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1047 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    60 42 51 80 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1065 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 60 15 80 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3459 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 60 42 15 133 3 15 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3477 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_0937_0246 :
    rowColumnCheck integerGrams directData pair0937 246 = true :=
  row_decoded_column integerGrams directData pair0937 pair0246 246 pair_query0246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937 pair0246 15 52 3 51 0 0 0 0 0 pair_query0937.permutations pair_query0246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0937 pair0246 937 246 149 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0937 pair_query0246 holo_map149 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 51
    52 64 1 13 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 51 3 52 213 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1056 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 51 15 213 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 3 15 64 1 28 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1123 (by decide +kernel) )) scalar065_10)

theorem coefficient_0937_0308 :
    rowColumnCheck integerGrams directData pair0937 308 = true :=
  row_decoded_column integerGrams directData pair0937 pair0308 308 pair_query0308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0308 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937 pair0308 15 52 4 50 0 0 0 0 0 pair_query0937.permutations pair_query0308.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0937 pair0308 937 308 149 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0937 pair_query0308 holo_map149 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 50
    52 196 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 50 4 52 81 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 50 15 81 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 4 15 196 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0283
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0937_0369 :
    rowColumnCheck integerGrams directData pair0937 369 = true :=
  row_decoded_column integerGrams directData pair0937 pair0369 369 pair_query0369.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0369 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0937 pair0369 15 52 5 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0937.permutations
    pair_query0369.permutations (row_hnum_of_cached_queries integerGrams directData pair0937 pair0369 937 369 149 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0937
    pair_query0369 holo_map149 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 49 52 204 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    49 5 52 89 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1054 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 49 15 89 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3489
    ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 5 15 204 2 15 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3533 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0937_0429 :
    rowColumnCheck integerGrams directData pair0937 429 = true :=
  row_decoded_column integerGrams directData pair0937 pair0429 429 pair_query0429.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0429 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937
    pair0429 15 52 6 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0937.permutations pair_query0429.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0937 pair0429 937 429 149 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0937 pair_query0429 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 48 52 76 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1011 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 6 52 217 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1053 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 48 15 217 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3490 ordered_query3231
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 6 15 76 2 15 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) )) scalar056_06)

theorem coefficient_0937_0488 :
    rowColumnCheck integerGrams directData pair0937 488 = true :=
  row_decoded_column integerGrams directData pair0937 pair0488 488 pair_query0488.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0488 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937 pair0488 15 52 7 47 0 0 0 0 0 pair_query0937.permutations pair_query0488.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0937 pair0488 937 488 149 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0937 pair_query0488 holo_map149 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 47
    52 68 1 33 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1328 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 47 7 52 209 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 47 15 209 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3491 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 7 15 68 1 18 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0743 (by decide +kernel) )) scalar065_10)

theorem coefficient_0937_0724 :
    rowColumnCheck integerGrams directData pair0937 724 = true :=
  row_decoded_column integerGrams directData pair0937 pair0724 724 pair_query0724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0724 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937
    pair0724 15 52 11 53 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0937.permutations pair_query0724.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0937 pair0724 937 724 149 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0937 pair_query0724 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 53 52 4 1 33 38 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1016 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 11 52 145 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1058 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 53 15 145 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3495 ordered_query3566
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 11 15 4 1 28 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1143 (by decide +kernel) )) scalar036_01)

theorem coefficient_0937_0937 :
    rowColumnCheck integerGrams directData pair0937 937 = true :=
  row_decoded_column integerGrams directData pair0937 pair0937 937 pair_query0937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair0937 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937
    pair0937 15 52 15 52 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0937.permutations pair_query0937.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0937 pair0937 937 937 149 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0937 pair_query0937 holo_map149 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 52 52 0 0 15 52 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 15 52 149 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1057 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 52 15 149 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3499 ordered_query3499
    mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 15 15 0 0 52 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3536 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3499 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0937_1921 :
    rowColumnCheck integerGrams directData pair0937 1921 = true :=
  row_decoded_column integerGrams directData pair0937 pair1921 1921 pair_query1921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair1921 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0937
    pair1921 15 52 40 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0937.permutations pair_query1921.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0937 pair1921 937 1921 149 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0937 pair_query1921 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 61 52 65 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1045 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 40 52 212 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1066 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 61 15 212 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3524 ordered_query4102
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 40 15 65 2 22 13 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3545 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) )) scalar056_06)

theorem coefficient_0937_1946 :
    rowColumnCheck integerGrams directData pair0937 1946 = true :=
  row_decoded_column integerGrams directData pair0937 pair1946 1946 pair_query1946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0937 pair1946 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0937 pair1946 15 52 41 60 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0937.permutations
    pair_query1946.permutations (row_hnum_of_cached_queries integerGrams directData pair0937 pair1946 937 1946 149 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0937
    pair_query1946 holo_map149 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 60 52 197 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1046 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    60 41 52 80 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1065 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 60 15 80 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3525 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 60 41 15 197 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3544 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0938_0050 :
    rowColumnCheck integerGrams directData pair0938 50 = true :=
  row_decoded_column integerGrams directData pair0938 pair0050 50 pair_query0050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0050 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0938 pair0050 15 53 0 50 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0938.permutations
    pair_query0050.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair0050 938 50 145 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query0050 holo_map145 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 50 53 192 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    50 0 53 81 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1055 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 50 15 81 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3551
    ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 0 15 192 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3601 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0938_0115 :
    rowColumnCheck integerGrams directData pair0938 115 = true :=
  row_decoded_column integerGrams directData pair0938 pair0115 115 pair_query0115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0938 pair0115 15 53 1 49 0 0 0 0 0 pair_query0938.permutations pair_query0115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0938 pair0115 938 115 145 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0938 pair_query0115 holo_map145 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    1 49 53 200 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 49 1 53 89 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1054 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 49 15 89 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 1 15 200 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0938_0179 :
    rowColumnCheck integerGrams directData pair0938 179 = true :=
  row_decoded_column integerGrams directData pair0938 pair0179 179 pair_query0179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0938 pair0179 15 53 2 48 0 0 0 0 0 pair_query0938.permutations pair_query0179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0938 pair0179 938 179 145 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0938 pair_query0179 holo_map145 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    2 48 53 72 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 48 2 53 217 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1053 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 48 15 217 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 2 15 72 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0938_0242 :
    rowColumnCheck integerGrams directData pair0938 242 = true :=
  row_decoded_column integerGrams directData pair0938 pair0242 242 pair_query0242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0242 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0938 pair0242 15 53 3 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0938.permutations
    pair_query0242.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair0242 938 242 145 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query0242 holo_map145 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 47 53 64 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1008 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    47 3 53 209 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1052 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 47 15 209 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3554
    ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 3 15 64 1 18 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0723
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0938_0492 :
    rowColumnCheck integerGrams directData pair0938 492 = true :=
  row_decoded_column integerGrams directData pair0938 pair0492 492 pair_query0492.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0492 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0938 pair0492 15 53 7 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0938.permutations
    pair_query0492.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair0492 938 492 145 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query0492 holo_map145 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 51 53 68 1 33 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1012 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 51 7 53 213 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1056 ordered_query0522 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 51 15 213 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3558 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 51 7 15 68 1 38 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3602 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1543 (by decide +kernel) )) scalar063_00)

theorem coefficient_0938_0723 :
    rowColumnCheck integerGrams directData pair0938 723 = true :=
  row_decoded_column integerGrams directData pair0938 pair0723 723 pair_query0723.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0723 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0938 pair0723 15 53 11 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0938.permutations
    pair_query0723.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair0723 938 723 145 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query0723 holo_map145 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 52 53 4 1 33 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1016 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    52 11 53 149 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1057 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 52 15 149 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3562
    ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 11 15 4 1 38 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3603 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1543
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0938_0938 :
    rowColumnCheck integerGrams directData pair0938 938 = true :=
  row_decoded_column integerGrams directData pair0938 pair0938 938 pair_query0938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair0938 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0938
    pair0938 15 53 15 53 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0938.permutations pair_query0938.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0938 pair0938 938 938 145 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0938 pair_query0938 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 53 53 0 0 15 53 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53
    15 53 145 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1058 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 53 15 145 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3566
    ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 15 15 0 0 53 15 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3604 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3566 (by decide +kernel) )) scalar063_06)

theorem coefficient_0938_1137 :
    rowColumnCheck integerGrams directData pair0938 1137 = true :=
  row_decoded_column integerGrams directData pair0938 pair1137 1137 pair_query1137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1137 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0938 pair1137 15 53 19 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0938.permutations
    pair_query1137.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair1137 938 1137 145 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query1137 holo_map145 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 54 53 66 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1024 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    54 19 53 211 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1059 ordered_query1326 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 19 54 15 211 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3570
    ordered_query3633 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 19 15 66 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3605 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
