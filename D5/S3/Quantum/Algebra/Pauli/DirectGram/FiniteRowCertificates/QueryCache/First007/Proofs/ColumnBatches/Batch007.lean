/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch007.coefficient_0488_1921
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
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

theorem coefficient_0488_1921 :
    rowColumnCheck integerGrams directData pair0488 1921 = true :=
  row_decoded_column integerGrams directData pair0488 pair1921 1921 pair_query1921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair1921 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0488 pair1921 7 47 40 61 0 0 0 0 0 pair_query0488.permutations pair_query1921.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0488 pair1921 488 1921 149 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0488 pair_query1921 holo_map149 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    40 61 47 5 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0509 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 61 40 47 144 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 61 7 144 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 40 7 5 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3210 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0488_1946 :
    rowColumnCheck integerGrams directData pair0488 1946 = true :=
  row_decoded_column integerGrams directData pair0488 pair1946 1946 pair_query1946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0488 pair1946 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0488 pair1946 7 47 41 60 0 0 0 0 0 pair_query0488.permutations pair_query1946.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0488 pair1946 488 1946 149 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0488 pair_query1946 holo_map149 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    41 60 47 129 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 60 41 47 20 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0529 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 60 7 20 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 41 7 129 2 20 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3209 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0489_0182 :
    rowColumnCheck integerGrams directData pair0489 182 = true :=
  row_decoded_column integerGrams directData pair0489 pair0182 182 pair_query0182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489 pair0182 7 48 2 51 0 0 0 0 0 pair_query0489.permutations pair_query0182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0489 pair0182 489 182 157 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0182 holo_map157 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    51 48 12 2 19 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 51 2 48 145 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query0182 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 51 7 145 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 2 7 12 2 6 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0489_0307 :
    rowColumnCheck integerGrams directData pair0489 307 = true :=
  row_decoded_column integerGrams directData pair0489 pair0307 307 pair_query0307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0307 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489 pair0307 7 48 4 49 0 0 0 0 0 pair_query0489.permutations pair_query0307.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0489 pair0307 489 307 157 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0307 holo_map157 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4
    49 48 128 1 11 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 49 4 48 29 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0518 ordered_query0316 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 4 49 7 29 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3220 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 4 7 128 1 38 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1521 (by decide +kernel) )) scalar065_10)

theorem coefficient_0489_0370 :
    rowColumnCheck integerGrams directData pair0489 370 = true :=
  row_decoded_column integerGrams directData pair0489 pair0370 370 pair_query0370.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0370 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489
    pair0370 7 48 5 50 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0489.permutations pair_query0370.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0489 pair0370 489 370 157 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0370
    holo_map157 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 50 48 136 1 31 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0474 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    50 5 48 21 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0519 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 50 7 21 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3221
    ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 5 7 136 1 28 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1141
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0489_0428 :
    rowColumnCheck integerGrams directData pair0489 428 = true :=
  row_decoded_column integerGrams directData pair0489 pair0428 428 pair_query0428.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0428 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489 pair0428 7 48 6 47 0 0 0 0 0 pair_query0489.permutations pair_query0428.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0489 pair0428 489 428 157 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0428 holo_map157 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    47 48 8 1 31 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 47 6 48 149 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0039
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 47 7 149 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3222 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 6 7 8 1 18 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0741 (by decide +kernel) )) scalar065_10)

theorem coefficient_0489_0489 :
    rowColumnCheck integerGrams directData pair0489 489 = true :=
  row_decoded_column integerGrams directData pair0489 pair0489 489 pair_query0489.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0489 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489
    pair0489 7 48 7 48 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0489.permutations pair_query0489.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0489 pair0489 489 489 157 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0489 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 48 48 0 0 7 48 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 48 7
    48 157 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0517 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 48 7 157 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3223
    ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 7 7 0 0 48 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3264 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3223 (by decide +kernel) )) scalar056_13)

theorem coefficient_0489_0668 :
    rowColumnCheck integerGrams directData pair0489 668 = true :=
  row_decoded_column integerGrams directData pair0489 pair0668 668 pair_query0668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0668 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489
    pair0668 7 48 10 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0489.permutations pair_query0668.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0489 pair0668 489 668 157 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0489 pair_query0668 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 53 48 72 2 27 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0479 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 53 10 48 213 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0522 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 53 7 213 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3226 ordered_query3558
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 10 7 72 2 6 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) )) scalar056_06)

theorem coefficient_0489_0885 :
    rowColumnCheck integerGrams directData pair0489 885 = true :=
  row_decoded_column integerGrams directData pair0489 pair0885 885 pair_query0885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair0885 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0489 pair0885 7 48 14 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0489.permutations
    pair_query0885.permutations (row_hnum_of_cached_queries integerGrams directData pair0489 pair0885 489 885 157 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0489
    pair_query0885 holo_map157 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 52 48 76 2 23 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    52 14 48 209 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0521 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 52 7 209 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3230 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    52 14 7 76 2 6 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3268 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0194 (by decide +kernel) )) scalar056_02)

theorem coefficient_0489_1894 :
    rowColumnCheck integerGrams directData pair0489 1894 = true :=
  row_decoded_column integerGrams directData pair0489 pair1894 1894 pair_query1894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair1894 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0489
    pair1894 7 48 39 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0489.permutations pair_query1894.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0489 pair1894 489 1894 157 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0489 pair_query1894
    holo_map157 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 61 48 13 3 4 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0508 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    61 39 48 144 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0530 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 61 7 144 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3255 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 61 39 7 13 3 14 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3277 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_0489_1945 :
    rowColumnCheck integerGrams directData pair0489 1945 = true :=
  row_decoded_column integerGrams directData pair0489 pair1945 1945 pair_query1945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0489 pair1945 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0489 pair1945 7 48 41 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0489.permutations
    pair_query1945.permutations (row_hnum_of_cached_queries integerGrams directData pair0489 pair1945 489 1945 157 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0489
    pair_query1945 holo_map157 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 59 48 129 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0510 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    59 41 48 28 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0528 ordered_query2795 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 41 59 7 28 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3257
    ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 59 41 7 129 2 23 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3275 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0490_0117 :
    rowColumnCheck integerGrams directData pair0490 117 = true :=
  row_decoded_column integerGrams directData pair0490 pair0117 117 pair_query0117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490 pair0117 7 49 1 51 0 0 0 0 0 pair_query0490.permutations pair_query0117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0490 pair0117 490 117 29 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0490 pair_query0117 holo_map029 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 51
    49 140 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 51 1 49 145 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query0116 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 1 51 7 145 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 1 7 140 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0490_0306 :
    rowColumnCheck integerGrams directData pair0490 306 = true :=
  row_decoded_column integerGrams directData pair0490 pair0306 306 pair_query0306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0306 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490 pair0306 7 49 4 48 0 0 0 0 0 pair_query0490.permutations pair_query0306.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0490 pair0306 490 306 29 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0490 pair_query0306 holo_map029 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 48
    49 128 1 11 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 48 4 49 157 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0517 ordered_query0317 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 4 48 7 157 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3287 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 4 7 128 1 28 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0490_0367 :
    rowColumnCheck integerGrams directData pair0490 367 = true :=
  row_decoded_column integerGrams directData pair0490 pair0367 367 pair_query0367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0367 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490 pair0367 7 49 5 47 0 0 0 0 0 pair_query0490.permutations pair_query0367.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0490 pair0367 490 367 29 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0490 pair_query0367 holo_map029 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 47
    49 136 1 31 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 47 5 49 149 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 47 7 149 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3288 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 5 7 136 1 18 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0741 (by decide +kernel) )) scalar065_10)

theorem coefficient_0490_0431 :
    rowColumnCheck integerGrams directData pair0490 431 = true :=
  row_decoded_column integerGrams directData pair0490 pair0431 431 pair_query0431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0431 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490
    pair0431 7 49 6 50 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0490.permutations pair_query0431.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0490 pair0431 490 431 29 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0490 pair_query0431 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 50 49 8 1 31 38 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0475 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 6 49 21 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0519 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 50 7 21 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3289 ordered_query3357 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 6 7 8 1 28 21 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1141 (by decide +kernel) )) scalar036_01)

theorem coefficient_0490_0490 :
    rowColumnCheck integerGrams directData pair0490 490 = true :=
  row_decoded_column integerGrams directData pair0490 pair0490 490 pair_query0490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0490 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490
    pair0490 7 49 7 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0490.permutations pair_query0490.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0490 pair0490 490 490 29 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0490 pair_query0490 holo_map029 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 49 49 0 0 7 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 7 49 29 3 4 4 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0518 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 49 7 29 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3290 ordered_query3290 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 7 7 0 0 49 7 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3290 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0490_0611 :
    rowColumnCheck integerGrams directData pair0490 611 = true :=
  row_decoded_column integerGrams directData pair0490 pair0611 611 pair_query0611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0611 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0490 pair0611 7 49 9 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0490.permutations
    pair_query0611.permutations (row_hnum_of_cached_queries integerGrams directData pair0490 pair0611 490 611 29 3 4 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0490
    pair_query0611 holo_map029 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 53 49 200 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    53 9 49 213 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0522 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 53 7 213 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3292 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    53 9 7 200 2 6 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3336 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0190 (by decide +kernel) )) scalar056_02)

theorem coefficient_0490_0832 :
    rowColumnCheck integerGrams directData pair0490 832 = true :=
  row_decoded_column integerGrams directData pair0490 pair0832 832 pair_query0832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair0832 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490
    pair0832 7 49 13 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0490.permutations pair_query0832.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0490 pair0832 490 832 29 3 4 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0490 pair_query0832 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 52 49 204 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 52 13 49 209 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0521 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 52 7 209 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3296 ordered_query3491
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 13 7 204 2 6 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) )) scalar056_06)

theorem coefficient_0490_1866 :
    rowColumnCheck integerGrams directData pair0490 1866 = true :=
  row_decoded_column integerGrams directData pair0490 pair1866 1866 pair_query1866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair1866 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0490 pair1866 7 49 38 61 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0490.permutations
    pair_query1866.permutations (row_hnum_of_cached_queries integerGrams directData pair0490 pair1866 490 1866 29 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0490
    pair_query1866 holo_map029 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 61 49 141 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0507 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    61 38 49 144 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0530 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 61 7 144 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3321 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 61 38 7 141 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3344 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0490_1944 :
    rowColumnCheck integerGrams directData pair0490 1944 = true :=
  row_decoded_column integerGrams directData pair0490 pair1944 1944 pair_query1944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0490 pair1944 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0490
    pair1944 7 49 41 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0490.permutations pair_query1944.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0490 pair1944 490 1944 29 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0490 pair_query1944 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 58 49 129 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0510 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 58 41 49 156 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0527 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 41 58 7 156 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3324 ordered_query3893
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 41 7 129 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3341 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0491_0051 :
    rowColumnCheck integerGrams directData pair0491 51 = true :=
  row_decoded_column integerGrams directData pair0491 pair0051 51 pair_query0051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0051 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0491 pair0051 7 50 0 51 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0491.permutations
    pair_query0051.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair0051 491 51 21 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query0051 holo_map021 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 51 50 132 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    51 0 50 145 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0520 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 51 7 145 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3350
    ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 0 7 132 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3401 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0491_0305 :
    rowColumnCheck integerGrams directData pair0491 305 = true :=
  row_decoded_column integerGrams directData pair0491 pair0305 305 pair_query0305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0305 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0491 pair0305 7 50 4 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0491.permutations
    pair_query0305.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair0305 491 305 21 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query0305 holo_map021 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 47 50 128 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0473 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    47 4 50 149 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0516 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 4 47 7 149 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3354
    ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 4 7 128 1 18 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0491_0368 :
    rowColumnCheck integerGrams directData pair0491 368 = true :=
  row_decoded_column integerGrams directData pair0491 pair0368 368 pair_query0368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0368 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0491 pair0368 7 50 5 48 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0491.permutations
    pair_query0368.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair0368 491 368 21 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query0368 holo_map021 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 48 50 136 1 31 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0474 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 48 5 50 157 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0517 ordered_query0385 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 48 7 157 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3355 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 48 5 7 136 1 38 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3398 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541 (by decide +kernel) )) scalar063_00)

theorem coefficient_0491_0430 :
    rowColumnCheck integerGrams directData pair0491 430 = true :=
  row_decoded_column integerGrams directData pair0491 pair0430 430 pair_query0430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0430 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0491 pair0430 7 50 6 49 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0491.permutations
    pair_query0430.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair0430 491 430 21 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query0430 holo_map021 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 49 50 8 1 31 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0475 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    49 6 50 29 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0518 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 49 7 29 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3356
    ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 6 7 8 1 38 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3399 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0491_0491 :
    rowColumnCheck integerGrams directData pair0491 491 = true :=
  row_decoded_column integerGrams directData pair0491 pair0491 491 pair_query0491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0491 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0491
    pair0491 7 50 7 50 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0491.permutations pair_query0491.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0491 pair0491 491 491 21 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0491 pair_query0491 holo_map021 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 50 50 0 0 7 50 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 7 50 21 2 4 4 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0519 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 50 7 21 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3357 ordered_query3357 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 7 7 0 0 50 7 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3357 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0491_0553 :
    rowColumnCheck integerGrams directData pair0491 553 = true :=
  row_decoded_column integerGrams directData pair0491 pair0553 553 pair_query0553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0491 pair0553 7 50 8 53 0 0 0 0 0 pair_query0491.permutations pair_query0553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0491 pair0553 491 553 21 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0491 pair_query0553 holo_map021 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 53
    50 192 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 53 8 50 213 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0522 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 8 53 7 213 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3358 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 8 7 192 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_0491_0778 :
    rowColumnCheck integerGrams directData pair0491 778 = true :=
  row_decoded_column integerGrams directData pair0491 pair0778 778 pair_query0778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair0778 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0491 pair0778 7 50 12 52 0 0 0 0 0 pair_query0491.permutations pair_query0778.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0491 pair0778 491 778 21 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0491 pair_query0778 holo_map021 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 52
    50 196 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 52 12 50 209 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0521 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 52 7 209 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3362 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 12 7 196 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0811 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0491_1184 :
    rowColumnCheck integerGrams directData pair0491 1184 = true :=
  row_decoded_column integerGrams directData pair0491 pair1184 1184 pair_query1184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1184 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0491 pair1184 7 50 20 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0491.permutations
    pair_query1184.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair1184 491 1184 21 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query1184 holo_map021 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 54 50 130 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0489 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    54 20 50 151 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0523 ordered_query1390 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 20 54 7 151 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3370
    ordered_query3625 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 20 7 130 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3404 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0491_1486 :
    rowColumnCheck integerGrams directData pair0491 1486 = true :=
  row_decoded_column integerGrams directData pair0491 pair1486 1486 pair_query1486.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1486 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0491 pair1486 7 50 27 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0491.permutations
    pair_query1486.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair1486 491 1486 21 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query1486 holo_map021 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 55 50 162 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0496 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    55 27 50 183 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0524 ordered_query1859 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 27 55 7 183 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3377
    ordered_query3692 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 27 7 162 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3405 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0491_1739 :
    rowColumnCheck integerGrams directData pair0491 1739 = true :=
  row_decoded_column integerGrams directData pair0491 pair1739 1739 pair_query1739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1739 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0491 pair1739 7 50 34 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0491.permutations
    pair_query1739.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair1739 491 1739 21 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query1739 holo_map021 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 56 50 160 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0503 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 56 34 50 181 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0525 ordered_query2328 mixed_map181 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 34 56 7 181 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3384 ordered_query3759 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    56 34 7 160 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3406 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0491_1837 :
    rowColumnCheck integerGrams directData pair0491 1837 = true :=
  row_decoded_column integerGrams directData pair0491 pair1837 1837 pair_query1837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0491 pair1837 7 50 37 61 0 0 0 0 0 pair_query0491.permutations pair_query1837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0491 pair1837 491 1837 21 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0491 pair_query1837 holo_map021 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    37 61 50 133 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 61 37 50 144 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query2529 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 61 7 144 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3387 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 61 37 7 133 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3411 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0491_1943 :
    rowColumnCheck integerGrams directData pair0491 1943 = true :=
  row_decoded_column integerGrams directData pair0491 pair1943 1943 pair_query1943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1943 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0491 pair1943 7 50 41 57 0 0 0 0 0 pair_query0491.permutations pair_query1943.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0491 pair1943 491 1943 21 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0491 pair_query1943 holo_map021 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    41 57 50 129 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 57 41 50 148 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 41 57 7 148 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3391 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 41 7 129 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3407 ordered_query2754 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0491_1974 :
    rowColumnCheck integerGrams directData pair0491 1974 = true :=
  row_decoded_column integerGrams directData pair0491 pair1974 1974 pair_query1974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1974 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0491
    pair1974 7 50 42 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0491.permutations pair_query1974.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0491 pair1974 491 1974 21 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0491 pair_query1974 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 42 63 50 193 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0511 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 63 42 50 212 3 5 17 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0532 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 63 7 212 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3392 ordered_query4228
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 42 7 193 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3413 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0491_1997 :
    rowColumnCheck integerGrams directData pair0491 1997 = true :=
  row_decoded_column integerGrams directData pair0491 pair1997 1997 pair_query1997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0491 pair1997 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0491 pair1997 7 50 43 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0491.permutations
    pair_query1997.permutations (row_hnum_of_cached_queries integerGrams directData pair0491 pair1997 491 1997 21 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0491
    pair_query1997 holo_map021 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 62 50 197 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0512 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    62 43 50 208 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0531 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 62 7 208 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3393 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    62 43 7 197 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3412 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0492_0050 :
    rowColumnCheck integerGrams directData pair0492 50 = true :=
  row_decoded_column integerGrams directData pair0492 pair0050 50 pair_query0050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0050 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0492 pair0050 7 51 0 50 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0492.permutations
    pair_query0050.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair0050 492 50 145 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query0050 holo_map145 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 50 51 132 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    50 0 51 21 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0519 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 50 7 21 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3417
    ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 0 7 132 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3467 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0492_0115 :
    rowColumnCheck integerGrams directData pair0492 115 = true :=
  row_decoded_column integerGrams directData pair0492 pair0115 115 pair_query0115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0492 pair0115 7 51 1 49 0 0 0 0 0 pair_query0492.permutations pair_query0115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0492 pair0115 492 115 145 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0492 pair_query0115 holo_map145 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    49 51 140 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 49 1 51 29 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0518 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 49 7 29 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 1 7 140 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0492_0179 :
    rowColumnCheck integerGrams directData pair0492 179 = true :=
  row_decoded_column integerGrams directData pair0492 pair0179 179 pair_query0179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0492 pair0179 7 51 2 48 0 0 0 0 0 pair_query0492.permutations pair_query0179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0492 pair0179 492 179 145 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0492 pair_query0179 holo_map145 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    48 51 12 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 48 2 51 157 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0517 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0072
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 48 7 157 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 2 7 12 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0492_0242 :
    rowColumnCheck integerGrams directData pair0492 242 = true :=
  row_decoded_column integerGrams directData pair0492 pair0242 242 pair_query0242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0242 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0492 pair0242 7 51 3 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0492.permutations
    pair_query0242.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair0242 492 242 145 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query0242 holo_map145 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 47 51 4 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0472 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    47 3 51 149 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0516 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 47 7 149 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3420
    ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 3 7 4 1 18 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0723
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0492_0492 :
    rowColumnCheck integerGrams directData pair0492 492 = true :=
  row_decoded_column integerGrams directData pair0492 pair0492 492 pair_query0492.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0492 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0492
    pair0492 7 51 7 51 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0492.permutations pair_query0492.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0492 pair0492 492 492 145 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0492 pair_query0492 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 51 51 0 0 7 51 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 7
    51 145 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0520 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 51 7 145 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3424
    ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 7 7 0 0 51 7 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3468 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3424 (by decide +kernel) )) scalar063_06)

theorem coefficient_0492_0723 :
    rowColumnCheck integerGrams directData pair0492 723 = true :=
  row_decoded_column integerGrams directData pair0492 pair0723 723 pair_query0723.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0723 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0492 pair0723 7 51 11 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0492.permutations
    pair_query0723.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair0723 492 723 145 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query0723 holo_map145 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 52 51 64 1 33 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0480 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 52 11 51 209 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0521 ordered_query0788 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 52 7 209 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3428 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 52 11 7 64 1 38 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3469 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1543 (by decide +kernel) )) scalar063_00)

theorem coefficient_0492_0938 :
    rowColumnCheck integerGrams directData pair0492 938 = true :=
  row_decoded_column integerGrams directData pair0492 pair0938 938 pair_query0938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair0938 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0492 pair0938 7 51 15 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0492.permutations
    pair_query0938.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair0938 492 938 145 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query0938 holo_map145 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 53 51 68 1 23 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0484 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 53 15 51 213 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0522 ordered_query1056 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 53 7 213 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3432 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 53 15 7 68 1 28 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3470 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153 (by decide +kernel) )) scalar063_00)

theorem coefficient_0492_1137 :
    rowColumnCheck integerGrams directData pair0492 1137 = true :=
  row_decoded_column integerGrams directData pair0492 pair1137 1137 pair_query1137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1137 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0492 pair1137 7 51 19 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0492.permutations
    pair_query1137.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair1137 492 1137 145 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query1137 holo_map145 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 54 51 6 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0488 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    54 19 51 151 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0523 ordered_query1324 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 19 54 7 151 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3436
    ordered_query3625 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 19 7 6 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3471 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0492_1446 :
    rowColumnCheck integerGrams directData pair0492 1446 = true :=
  row_decoded_column integerGrams directData pair0492 pair1446 1446 pair_query1446.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1446 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0492 pair1446 7 51 26 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0492.permutations
    pair_query1446.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair1446 492 1446 145 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query1446 holo_map145 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 55 51 38 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0495 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    55 26 51 183 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0524 ordered_query1793 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 26 55 7 183 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3443
    ordered_query3692 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 26 7 38 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3472 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0492_1706 :
    rowColumnCheck integerGrams directData pair0492 1706 = true :=
  row_decoded_column integerGrams directData pair0492 pair1706 1706 pair_query1706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1706 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0492 pair1706 7 51 33 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0492.permutations
    pair_query1706.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair1706 492 1706 145 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query1706 holo_map145 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 56 51 36 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0502 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 56 33 51 181 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0525 ordered_query2262 mixed_map181 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 33 56 7 181 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3450 ordered_query3759 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    56 33 7 36 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3473 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0492_1836 :
    rowColumnCheck integerGrams directData pair0492 1836 = true :=
  row_decoded_column integerGrams directData pair0492 pair1836 1836 pair_query1836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1836 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0492 pair1836 7 51 37 60 0 0 0 0 0 pair_query0492.permutations pair_query1836.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0492 pair1836 492 1836 145 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0492 pair_query1836 holo_map145 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    37 60 51 133 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 60 37 51 20 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0529 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 60 7 20 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60 37 7 133 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3477 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0492_1864 :
    rowColumnCheck integerGrams directData pair0492 1864 = true :=
  row_decoded_column integerGrams directData pair0492 pair1864 1864 pair_query1864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1864 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0492
    pair1864 7 51 38 59 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0492.permutations pair_query1864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0492 pair1864 492 1864 145 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0492 pair_query1864 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 59 51 141 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0507 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 38 51 28 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0528 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 59 7 28 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3455 ordered_query3960
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 38 7 141 3 15 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3476 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0492_1891 :
    rowColumnCheck integerGrams directData pair0492 1891 = true :=
  row_decoded_column integerGrams directData pair0492 pair1891 1891 pair_query1891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1891 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0492 pair1891 7 51 39 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0492.permutations
    pair_query1891.permutations (row_hnum_of_cached_queries integerGrams directData pair0492 pair1891 492 1891 145 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0492
    pair_query1891 holo_map145 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 58 51 13 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0508 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    58 39 51 156 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0527 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 58 7 156 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3456 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    58 39 7 13 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3475 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0492_1917 :
    rowColumnCheck integerGrams directData pair0492 1917 = true :=
  row_decoded_column integerGrams directData pair0492 pair1917 1917 pair_query1917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0492 pair1917 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0492 pair1917 7 51 40 57 0 0 0 0 0 pair_query0492.permutations pair_query1917.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0492 pair1917 492 1917 145 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0492 pair_query1917 holo_map145 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    40 57 51 5 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0509 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 57 40 51 148 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 57 7 148 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3457 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 40 7 5 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query2687 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0493_0248 :
    rowColumnCheck integerGrams directData pair0493 248 = true :=
  row_decoded_column integerGrams directData pair0493 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493 pair0248 7 52 3 53 0 0 0 0 0 pair_query0493.permutations pair_query0248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0493 pair0248 493 248 209 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0493 pair_query0248 holo_map209 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    53 52 4 1 13 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0558 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 53 3 52 213 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0522 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 53 7 213 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 3 7 4 1 28 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1123 (by decide +kernel) )) scalar065_10)

theorem coefficient_0493_0493 :
    rowColumnCheck integerGrams directData pair0493 493 = true :=
  row_decoded_column integerGrams directData pair0493 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0493 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493
    pair0493 7 52 7 52 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0493.permutations pair_query0493.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0493 pair0493 493 493 209 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0493 pair_query0493 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 52 52 0 0 7 52 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0521 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 52 7
    52 209 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0521 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 52 7 209 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3491
    ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 7 7 0 0 52 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3491 (by decide +kernel) )) scalar056_13)

theorem coefficient_0493_0722 :
    rowColumnCheck integerGrams directData pair0493 722 = true :=
  row_decoded_column integerGrams directData pair0493 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0722 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493
    pair0722 7 52 11 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0493.permutations pair_query0722.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0493 pair0722 493 722 209 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0493 pair_query0722
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 51 52 64 1 33 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0480 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    51 11 52 145 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0520 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 51 7 145 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3495
    ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 11 7 64 1 28 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1143
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0493_0776 :
    rowColumnCheck integerGrams directData pair0493 776 = true :=
  row_decoded_column integerGrams directData pair0493 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0776 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493 pair0776 7 52 12 50 0 0 0 0 0 pair_query0493.permutations pair_query0776.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0493 pair0776 493 776 209 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0493 pair_query0776 holo_map209 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12
    50 52 196 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 50 12 52 21 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0519 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 50 7 21 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 12 7 196 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0811
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0493_0829 :
    rowColumnCheck integerGrams directData pair0493 829 = true :=
  row_decoded_column integerGrams directData pair0493 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0829 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493
    pair0829 7 52 13 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0493.permutations pair_query0829.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0493 pair0829 493 829 209 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0493 pair_query0829
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 49 52 204 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 13 52 29 3 4 6 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0518 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 49 7 29 3 12 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3497 ordered_query3290 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 13 7 204 2 15 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) )) scalar056_06)

theorem coefficient_0493_0881 :
    rowColumnCheck integerGrams directData pair0493 881 = true :=
  row_decoded_column integerGrams directData pair0493 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0881 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0493 pair0881 7 52 14 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0493.permutations
    pair_query0881.permutations (row_hnum_of_cached_queries integerGrams directData pair0493 pair0881 493 881 209 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0493
    pair_query0881 holo_map209 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 48 52 76 2 23 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    48 14 52 157 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0517 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 48 7 157 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3498
    ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 14 7 76 2 15 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3532 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0493_0932 :
    rowColumnCheck integerGrams directData pair0493 932 = true :=
  row_decoded_column integerGrams directData pair0493 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair0932 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493 pair0932 7 52 15 47 0 0 0 0 0 pair_query0493.permutations pair_query0932.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0493 pair0932 493 932 209 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0493 pair_query0932 holo_map209 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15
    47 52 68 1 23 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0928 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 47 15 52 149 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 47 7 149 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3499 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 15 7 68 1 18 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0753 (by decide +kernel) )) scalar065_10)

theorem coefficient_0493_1923 :
    rowColumnCheck integerGrams directData pair0493 1923 = true :=
  row_decoded_column integerGrams directData pair0493 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair1923 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0493 pair1923 7 52 40 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0493.permutations
    pair_query1923.permutations (row_hnum_of_cached_queries integerGrams directData pair0493 pair1923 493 1923 209 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0493
    pair_query1923 holo_map209 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 63 52 5 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0509 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    63 40 52 212 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0532 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 63 7 212 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3524 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    63 40 7 5 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3547 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0493_1995 :
    rowColumnCheck integerGrams directData pair0493 1995 = true :=
  row_decoded_column integerGrams directData pair0493 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0493 pair1995 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0493
    pair1995 7 52 43 60 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0493.permutations pair_query1995.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0493 pair1995 493 1995 209 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0493 pair_query1995
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 60 52 197 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0512 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    60 43 52 20 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0529 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 60 7 20 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3527 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 60 43 7 197 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3544 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_0494_0247 :
    rowColumnCheck integerGrams directData pair0494 247 = true :=
  row_decoded_column integerGrams directData pair0494 pair0247 247 pair_query0247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494 pair0247 7 53 3 52 0 0 0 0 0 pair_query0494.permutations pair_query0247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0494 pair0247 494 247 213 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0494 pair_query0247 holo_map213 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    52 53 4 1 13 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0548 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 52 3 53 209 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0521 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 52 7 209 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 3 7 4 1 38 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1523 (by decide +kernel) )) scalar065_10)

theorem coefficient_0494_0494 :
    rowColumnCheck integerGrams directData pair0494 494 = true :=
  row_decoded_column integerGrams directData pair0494 pair0494 494 pair_query0494.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0494 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494
    pair0494 7 53 7 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0494.permutations pair_query0494.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0494 pair0494 494 494 213 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0494 pair_query0494 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 53 53 0 0 7 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 53 7
    53 213 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0522 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 53 7 213 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3558
    ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 7 7 0 0 53 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3558 (by decide +kernel) )) scalar056_13)

theorem coefficient_0494_0550 :
    rowColumnCheck integerGrams directData pair0494 550 = true :=
  row_decoded_column integerGrams directData pair0494 pair0550 550 pair_query0550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0550 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494 pair0550 7 53 8 50 0 0 0 0 0 pair_query0494.permutations pair_query0550.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0494 pair0550 494 550 213 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0494 pair_query0550 holo_map213 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8
    50 53 192 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 50 8 53 21 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0519 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 50 7 21 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 8 7 192 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0494_0607 :
    rowColumnCheck integerGrams directData pair0494 607 = true :=
  row_decoded_column integerGrams directData pair0494 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0607 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0494 pair0607 7 53 9 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0494.permutations
    pair_query0607.permutations (row_hnum_of_cached_queries integerGrams directData pair0494 pair0607 494 607 213 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0494
    pair_query0607 holo_map213 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 49 53 200 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    49 9 53 29 3 4 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0518 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 49 7 29 3 13 9 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3560
    ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 9 7 200 2 15 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3600 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0494_0663 :
    rowColumnCheck integerGrams directData pair0494 663 = true :=
  row_decoded_column integerGrams directData pair0494 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0663 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494
    pair0663 7 53 10 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0494.permutations pair_query0663.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0494 pair0663 494 663 213 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0494 pair_query0663
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 48 53 72 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0479 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    48 10 53 157 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0517 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 48 7 157 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3561
    ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 10 7 72 2 15 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0494_0718 :
    rowColumnCheck integerGrams directData pair0494 718 = true :=
  row_decoded_column integerGrams directData pair0494 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494 pair0718 7 53 11 47 0 0 0 0 0 pair_query0494.permutations pair_query0718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0494 pair0718 494 718 213 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0494 pair_query0718 holo_map213 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11
    47 53 64 1 33 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 47 11 53 149 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 47 7 149 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3562 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 11 7 64 1 18 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0743 (by decide +kernel) )) scalar065_10)

theorem coefficient_0494_0936 :
    rowColumnCheck integerGrams directData pair0494 936 = true :=
  row_decoded_column integerGrams directData pair0494 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair0936 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494
    pair0936 7 53 15 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0494.permutations pair_query0936.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0494 pair0936 494 936 213 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0494 pair_query0936
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 51 53 68 1 23 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0484 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    51 15 53 145 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0520 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 51 7 145 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3566
    ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 15 7 68 1 38 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3602 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0494_1922 :
    rowColumnCheck integerGrams directData pair0494 1922 = true :=
  row_decoded_column integerGrams directData pair0494 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair1922 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0494
    pair1922 7 53 40 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0494.permutations pair_query1922.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0494 pair1922 494 1922 213 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0494 pair_query1922
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 62 53 5 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0509 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 62 40 53 208 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0531 ordered_query2733 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 62 7 208 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3591 ordered_query4161
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 40 7 5 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3613 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0494_1971 :
    rowColumnCheck integerGrams directData pair0494 1971 = true :=
  row_decoded_column integerGrams directData pair0494 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0494 pair1971 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0494 pair1971 7 53 42 60 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0494.permutations
    pair_query1971.permutations (row_hnum_of_cached_queries integerGrams directData pair0494 pair1971 494 1971 213 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0494
    pair_query1971 holo_map213 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 42 60 53 193 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0511 ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    60 42 53 20 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0529 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 60 7 20 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3593 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 60 42 7 193 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3611 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0495_0495 :
    rowColumnCheck integerGrams directData pair0495 495 = true :=
  row_decoded_column integerGrams directData pair0495 pair0495 495 pair_query0495.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0495 pair0495 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0495
    pair0495 7 54 7 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0495.permutations pair_query0495.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0495 pair0495 495 495 151 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0495 pair_query0495 holo_map151 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 54 54 0 0 7 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 54 7 54 151 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0523 ordered_query0523 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 7 54 7 151 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3625 ordered_query3625 mixed_map151
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 7 7 0 0 54 7 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3625 (by decide +kernel) ))
    scalar036_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
