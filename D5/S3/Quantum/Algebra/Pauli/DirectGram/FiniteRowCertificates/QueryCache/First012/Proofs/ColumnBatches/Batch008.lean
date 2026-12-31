/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch008.coefficient_0779_1920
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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

theorem coefficient_0779_1920 :
    rowColumnCheck integerGrams directData pair0779 1920 = true :=
  row_decoded_column integerGrams directData pair0779 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1920 12 53 40 60 0 0 0 0 0 pair_query0779.permutations pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1920 779 1920 17 1 6 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    40 60 53 193 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 40 53 208 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query2733 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 60 12 208 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3591 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 60 40 12 193 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3611 ordered_query2692 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_1947 :
    rowColumnCheck integerGrams directData pair0779 1947 = true :=
  row_decoded_column integerGrams directData pair0779 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1947 12 53 41 61 0 0 0 0 0 pair_query0779.permutations pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1947 779 1947 17 1 6 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    41 61 53 69 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 61 41 53 84 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 61 12 84 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3592 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 61 41 12 69 2 23 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3612 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_1973 :
    rowColumnCheck integerGrams directData pair0779 1973 = true :=
  row_decoded_column integerGrams directData pair0779 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1973 12 53 42 62 0 0 0 0 0 pair_query0779.permutations pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1973 779 1973 17 1 6 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    42 62 53 5 2 9 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 42 53 20 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 62 12 20 2 23 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3593 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 42 12 5 2 23 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3613 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_1998 :
    rowColumnCheck integerGrams directData pair0779 1998 = true :=
  row_decoded_column integerGrams directData pair0779 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair1998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair1998 12 53 43 63 0 0 0 0 0 pair_query0779.permutations pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair1998 779 1998 17 1 6 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 63 53 1 1 6 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0276 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 43 53 16 1 6 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 63 12 16 1 26 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 43 12 1 1 26 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3614 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_2022 :
    rowColumnCheck integerGrams directData pair0779 2022 = true :=
  row_decoded_column integerGrams directData pair0779 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair2022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair2022 12 53 44 64 0 0 0 0 0 pair_query0779.permutations pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair2022 779 2022 17 1 6 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    44 64 53 67 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query4341 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 64 44 53 82 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0868 ordered_query3001 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 44 64 12 82 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3595 ordered_query4300
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 64 44 12 67 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3615 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_2045 :
    rowColumnCheck integerGrams directData pair0779 2045 = true :=
  row_decoded_column integerGrams directData pair0779 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair2045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair2045 12 53 45 65 0 0 0 0 0 pair_query0779.permutations pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair2045 779 2045 17 1 6 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    45 65 53 99 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query4408 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 65 45 53 114 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0869 ordered_query3068 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 45 65 12 114 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3596 ordered_query4367
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 65 45 12 99 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3616 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0779_2067 :
    rowColumnCheck integerGrams directData pair0779 2067 = true :=
  row_decoded_column integerGrams directData pair0779 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0779 pair2067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0779 pair2067 12 53 46 66 0 0 0 0 0 pair_query0779.permutations pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0779 pair2067 779 2067 17 1 6 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0779 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    46 66 53 97 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0850 ordered_query4475 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 66 46 53 112 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0870 ordered_query3135 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 46 66 12 112 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3597 ordered_query4434
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 66 46 12 97 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3617 ordered_query3094 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0780_0780 :
    rowColumnCheck integerGrams directData pair0780 780 = true :=
  row_decoded_column integerGrams directData pair0780 pair0780 780 pair_query0780.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair0780 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0780 pair0780 12 54 12 54 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0780.permutations
    pair_query0780.permutations (row_hnum_of_cached_queries integerGrams directData pair0780 pair0780 780 780 83 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0780
    pair_query0780 holo_map083 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 54 54 0 0 12 54 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0858 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 54 12 54 83 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0858 ordered_query0858 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 12 54 12 83 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3630 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    54 12 12 0 0 54 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3672 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3630 (by decide +kernel) )) scalar030_06)

theorem coefficient_0780_0989 :
    rowColumnCheck integerGrams directData pair0780 989 = true :=
  row_decoded_column integerGrams directData pair0780 pair0989 989 pair_query0989.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair0989 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780
    pair0989 12 54 16 53 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0780.permutations pair_query0989.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0780 pair0989 780 989 83 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0780 pair_query0989 holo_map083
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 53 54 66 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0820 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53 16 54 17 1 6 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0857 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 16 53 12 17 1 17 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3634
    ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 53 16 12 66 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3671 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0780_1182 :
    rowColumnCheck integerGrams directData pair0780 1182 = true :=
  row_decoded_column integerGrams directData pair0780 pair1182 1182 pair_query1182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780 pair1182 12 54 20 52 0 0 0 0 0 pair_query0780.permutations pair_query1182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0780 pair1182 780 1182 83 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1182 holo_map083 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    20 52 54 70 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 20 54 21 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 52 12 21 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3638 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 20 12 70 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3670 ordered_query1352
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0780_1227 :
    rowColumnCheck integerGrams directData pair0780 1227 = true :=
  row_decoded_column integerGrams directData pair0780 pair1227 1227 pair_query1227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780 pair1227 12 54 21 51 0 0 0 0 0 pair_query0780.permutations pair_query1227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0780 pair1227 780 1227 83 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1227 holo_map083 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    21 51 54 6 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 21 54 85 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 51 12 85 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3639 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 21 12 6 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1419 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0780_1268 :
    rowColumnCheck integerGrams directData pair0780 1268 = true :=
  row_decoded_column integerGrams directData pair0780 pair1268 1268 pair_query1268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1268 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780
    pair1268 12 54 22 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0780.permutations pair_query1268.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0780 pair1268 780 1268 83 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1268 holo_map083
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 47 54 2 1 6 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0826 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47
    22 54 81 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0851 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 47 12 81 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3640
    ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 22 12 2 1 18 16 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3665 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0736 (by decide +kernel) )) scalar030_03)

theorem coefficient_0780_1564 :
    rowColumnCheck integerGrams directData pair0780 1564 = true :=
  row_decoded_column integerGrams directData pair0780 pair1564 1564 pair_query1564.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1564 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780 pair1564 12 54 29 56 0 0 0 0 0 pair_query0780.permutations pair_query1564.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0780 pair1564 780 1564 83 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1564 holo_map083 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29
    56 54 34 1 6 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 56 29 54 113 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0860 ordered_query1997 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 29 56 12 113 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3647 ordered_query3764
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 29 12 34 1 28 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0780_1801 :
    rowColumnCheck integerGrams directData pair0780 1801 = true :=
  row_decoded_column integerGrams directData pair0780 pair1801 1801 pair_query1801.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1801 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780 pair1801 12 54 36 55 0 0 0 0 0 pair_query0780.permutations pair_query1801.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0780 pair1801 780 1801 83 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1801 holo_map083 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36
    55 54 32 1 6 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 55 36 54 115 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query2466 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 36 55 12 115 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3654 ordered_query3697 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 36 12 32 1 38 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query3673 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1536 (by decide +kernel) )) scalar065_10)

theorem coefficient_0780_1999 :
    rowColumnCheck integerGrams directData pair0780 1999 = true :=
  row_decoded_column integerGrams directData pair0780 pair1999 1999 pair_query1999.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair1999 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780 pair1999 12 54 43 64 0 0 0 0 0 pair_query0780.permutations pair_query1999.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0780 pair1999 780 1999 83 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0780 pair_query1999 holo_map083 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 64 54 1 1 6 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 64 43 54 82 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0868 ordered_query2935 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 43 64 12 82 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3661 ordered_query4300
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 43 12 1 1 27 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1096 (by decide +kernel) )) scalar065_10)

theorem coefficient_0780_2021 :
    rowColumnCheck integerGrams directData pair0780 2021 = true :=
  row_decoded_column integerGrams directData pair0780 pair2021 2021 pair_query2021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0780 pair2021 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0780 pair2021 12 54 44 63 0 0 0 0 0 pair_query0780.permutations pair_query2021.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0780 pair2021 780 2021 83 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0780 pair_query2021 holo_map083 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    44 63 54 67 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query4275 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 44 54 16 1 6 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 63 12 16 1 27 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3662 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 63 44 12 67 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3681 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0781_0781 :
    rowColumnCheck integerGrams directData pair0781 781 = true :=
  row_decoded_column integerGrams directData pair0781 pair0781 781 pair_query0781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair0781 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0781 pair0781 12 55 12 55 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0781.permutations
    pair_query0781.permutations (row_hnum_of_cached_queries integerGrams directData pair0781 pair0781 781 781 115 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0781
    pair_query0781 holo_map115 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 55 55 0 0 12 55 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0859 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 55 12 55 115 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0859 ordered_query0859 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 12 55 12 115 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3697 ordered_query3697 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    55 12 12 0 0 55 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3740 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3697 (by decide +kernel) )) scalar030_06)

theorem coefficient_0781_1277 :
    rowColumnCheck integerGrams directData pair0781 1277 = true :=
  row_decoded_column integerGrams directData pair0781 pair1277 1277 pair_query1277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1277 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781 pair1277 12 55 22 56 0 0 0 0 0 pair_query0781.permutations pair_query1277.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0781 pair1277 781 1277 115 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1277 holo_map115 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 56 55 2 1 6 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0826 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 56 22 55 113 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0860 ordered_query1529 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 22 56 12 113 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3707 ordered_query3764
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 22 12 2 1 28 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0781_1318 :
    rowColumnCheck integerGrams directData pair0781 1318 = true :=
  row_decoded_column integerGrams directData pair0781 pair1318 1318 pair_query1318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1318 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781
    pair1318 12 55 23 53 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0781.permutations pair_query1318.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0781 pair1318 781 1318 115 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1318 holo_map115
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 53 55 98 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0827 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53 23 55 17 1 6 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0857 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 53 12 17 1 18 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3708
    ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 23 12 98 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3738 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0781_1483 :
    rowColumnCheck integerGrams directData pair0781 1483 = true :=
  row_decoded_column integerGrams directData pair0781 pair1483 1483 pair_query1483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1483 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781 pair1483 12 55 27 52 0 0 0 0 0 pair_query0781.permutations pair_query1483.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0781 pair1483 781 1483 115 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1483 holo_map115 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    27 52 55 102 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 27 55 21 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 52 12 21 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3712 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 27 12 102 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3737 ordered_query1821
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0781_1521 :
    rowColumnCheck integerGrams directData pair0781 1521 = true :=
  row_decoded_column integerGrams directData pair0781 pair1521 1521 pair_query1521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1521 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781 pair1521 12 55 28 51 0 0 0 0 0 pair_query0781.permutations pair_query1521.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0781 pair1521 781 1521 115 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1521 holo_map115 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    28 51 55 38 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 28 55 85 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 51 12 85 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3713 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 28 12 38 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3736 ordered_query1888 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0781_1555 :
    rowColumnCheck integerGrams directData pair0781 1555 = true :=
  row_decoded_column integerGrams directData pair0781 pair1555 1555 pair_query1555.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1555 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781
    pair1555 12 55 29 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0781.permutations pair_query1555.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0781 pair1555 781 1555 115 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1555 holo_map115
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29 47 55 34 1 6 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0833 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47
    29 55 81 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0851 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 47 12 81 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3714
    ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 29 12 34 1 18 16 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3732 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0736 (by decide +kernel) )) scalar030_03)

theorem coefficient_0781_1800 :
    rowColumnCheck integerGrams directData pair0781 1800 = true :=
  row_decoded_column integerGrams directData pair0781 pair1800 1800 pair_query1800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair1800 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781 pair1800 12 55 36 54 0 0 0 0 0 pair_query0781.permutations pair_query1800.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0781 pair1800 781 1800 115 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0781 pair_query1800 holo_map115 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    36 54 55 32 1 6 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 54 36 55 83 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query2467 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 36 54 12 83 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3721 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 36 12 32 1 28 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0781_2000 :
    rowColumnCheck integerGrams directData pair0781 2000 = true :=
  row_decoded_column integerGrams directData pair0781 pair2000 2000 pair_query2000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair2000 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781 pair2000 12 55 43 65 0 0 0 0 0 pair_query0781.permutations pair_query2000.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0781 pair2000 781 2000 115 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0781 pair_query2000 holo_map115 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 65 55 1 1 6 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 65 43 55 114 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0869 ordered_query2936 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 43 65 12 114 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3728 ordered_query4367
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 43 12 1 1 28 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0781_2043 :
    rowColumnCheck integerGrams directData pair0781 2043 = true :=
  row_decoded_column integerGrams directData pair0781 pair2043 2043 pair_query2043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0781 pair2043 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0781 pair2043 12 55 45 63 0 0 0 0 0 pair_query0781.permutations pair_query2043.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0781 pair2043 781 2043 115 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0781 pair_query2043 holo_map115 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    45 63 55 99 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query4276 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 45 55 16 1 6 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 63 12 16 1 28 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 63 45 12 99 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3748 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0782_0782 :
    rowColumnCheck integerGrams directData pair0782 782 = true :=
  row_decoded_column integerGrams directData pair0782 pair0782 782 pair_query0782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair0782 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0782 pair0782 12 56 12 56 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0782.permutations
    pair_query0782.permutations (row_hnum_of_cached_queries integerGrams directData pair0782 pair0782 782 782 113 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0782
    pair_query0782 holo_map113 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 56 56 0 0 12 56 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0860 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 56 12 56 113 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0860 ordered_query0860 First066Data.first066_mixed_map113
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 12 56 12 113 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3764 ordered_query3764 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 12 12 0 0 56 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3808 ordered_query0816
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3764 (by decide +kernel) )) scalar030_06)

theorem coefficient_0782_1276 :
    rowColumnCheck integerGrams directData pair0782 1276 = true :=
  row_decoded_column integerGrams directData pair0782 pair1276 1276 pair_query1276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782 pair1276 12 56 22 55 0 0 0 0 0 pair_query0782.permutations pair_query1276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0782 pair1276 782 1276 113 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1276 holo_map113 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 55 56 2 1 6 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0826 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 55 22 56 115 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query1530 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 22 55 12 115 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3774 ordered_query3697 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 22 12 2 1 38 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3807
    ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1536 (by decide +kernel) )) scalar065_10)

theorem coefficient_0782_1562 :
    rowColumnCheck integerGrams directData pair0782 1562 = true :=
  row_decoded_column integerGrams directData pair0782 pair1562 1562 pair_query1562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1562 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782 pair1562 12 56 29 54 0 0 0 0 0 pair_query0782.permutations pair_query1562.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0782 pair1562 782 1562 113 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1562 holo_map113 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    29 54 56 34 1 6 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 54 29 56 83 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query1999 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 29 54 12 83 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3781 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 29 12 34 1 38 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query1955
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1536 (by decide +kernel) )) scalar065_10)

theorem coefficient_0782_1598 :
    rowColumnCheck integerGrams directData pair0782 1598 = true :=
  row_decoded_column integerGrams directData pair0782 pair1598 1598 pair_query1598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1598 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782
    pair1598 12 56 30 53 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0782.permutations pair_query1598.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0782 pair1598 782 1598 113 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1598 holo_map113
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 53 56 96 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0834 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    30 56 17 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0857 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 53 12 17 1 19 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3782 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 53 30 12 96 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3805 ordered_query2022 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) )) scalar030_04)

theorem coefficient_0782_1735 :
    rowColumnCheck integerGrams directData pair0782 1735 = true :=
  row_decoded_column integerGrams directData pair0782 pair1735 1735 pair_query1735.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1735 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782 pair1735 12 56 34 52 0 0 0 0 0 pair_query0782.permutations pair_query1735.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0782 pair1735 782 1735 113 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1735 holo_map113 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    34 52 56 100 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0838 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 34 56 21 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 52 12 21 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3786 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52 34 12 100 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3804 ordered_query2290
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0782_1766 :
    rowColumnCheck integerGrams directData pair0782 1766 = true :=
  row_decoded_column integerGrams directData pair0782 pair1766 1766 pair_query1766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1766 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782 pair1766 12 56 35 51 0 0 0 0 0 pair_query0782.permutations pair_query1766.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0782 pair1766 782 1766 113 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1766 holo_map113 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    35 51 56 36 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 51 35 56 85 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 51 12 85 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3787 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 35 12 36 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3803 ordered_query2357
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0782_1793 :
    rowColumnCheck integerGrams directData pair0782 1793 = true :=
  row_decoded_column integerGrams directData pair0782 pair1793 1793 pair_query1793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair1793 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782
    pair1793 12 56 36 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0782.permutations pair_query1793.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0782 pair1793 782 1793 113 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0782 pair_query1793 holo_map113
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36 47 56 32 1 6 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0840 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47
    36 56 81 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0851 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 47 12 81 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3788
    ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 36 12 32 1 18 16 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3799 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0736 (by decide +kernel) )) scalar030_03)

theorem coefficient_0782_2001 :
    rowColumnCheck integerGrams directData pair0782 2001 = true :=
  row_decoded_column integerGrams directData pair0782 pair2001 2001 pair_query2001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair2001 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782 pair2001 12 56 43 66 0 0 0 0 0 pair_query0782.permutations pair_query2001.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0782 pair2001 782 2001 113 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0782 pair_query2001 holo_map113 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 66 56 1 1 6 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 66 43 56 112 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0870 ordered_query2937 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 43 66 12 112 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3795 ordered_query4434
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 43 12 1 1 29 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0782_2064 :
    rowColumnCheck integerGrams directData pair0782 2064 = true :=
  row_decoded_column integerGrams directData pair0782 pair2064 2064 pair_query2064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0782 pair2064 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0782 pair2064 12 56 46 63 0 0 0 0 0 pair_query0782.permutations pair_query2064.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0782 pair2064 782 2064 113 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0782 pair_query2064 holo_map113 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    46 63 56 97 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0850 ordered_query4277 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 46 56 16 1 6 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 63 12 16 1 29 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 63 46 12 97 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3815 ordered_query3094 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0783_0063 :
    rowColumnCheck integerGrams directData pair0783 63 = true :=
  row_decoded_column integerGrams directData pair0783 pair0063 63 pair_query0063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0063 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0783 pair0063 12 57 0 63 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0783.permutations
    pair_query0063.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair0063 783 63 80 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query0063 holo_map080 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 63 57 64 1 10 19 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    63 0 57 16 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0867 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 63 12 16 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 63 0 12 64 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3882 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) )) scalar030_05)

theorem coefficient_0783_0320 :
    rowColumnCheck integerGrams directData pair0783 320 = true :=
  row_decoded_column integerGrams directData pair0783 pair0320 320 pair_query0320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0320 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0783 pair0320 12 57 4 62 0 0 0 0 0 pair_query0783.permutations pair_query0320.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0783 pair0320 783 320 80 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0783 pair_query0320 holo_map080 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4
    62 57 68 1 30 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 4 57 20 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 62 12 20 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3823 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 4 12 68 1 9 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3881 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_0783_0561 :
    rowColumnCheck integerGrams directData pair0783 561 = true :=
  row_decoded_column integerGrams directData pair0783 pair0561 561 pair_query0561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0561 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0783 pair0561 12 57 8 61 0 0 0 0 0 pair_query0783.permutations pair_query0561.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0783 pair0561 783 561 80 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0783 pair_query0561 holo_map080 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8
    61 57 4 1 30 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 61 8 57 84 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 61 12 84 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3827 ordered_query4099 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 8 12 4 1 9 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880
    ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_0783_0783 :
    rowColumnCheck integerGrams directData pair0783 783 = true :=
  row_decoded_column integerGrams directData pair0783 pair0783 783 pair_query0783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0783 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0783
    pair0783 12 57 12 57 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0783.permutations pair_query0783.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0783 pair0783 783 783 80 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0783 pair_query0783 holo_map080 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 57 57 0 0 12 57 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816
    ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0861 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 12 57 80 2 1 1 28
    1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0861 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 57 12 80 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3831
    ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 12 12 0 0 57 12 67
    1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3876 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3831 (by decide +kernel) )) scalar030_07)

theorem coefficient_0783_0838 :
    rowColumnCheck integerGrams directData pair0783 838 = true :=
  row_decoded_column integerGrams directData pair0783 pair0838 838 pair_query0838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0838 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0783 pair0838 12 57 13 58 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0783.permutations
    pair_query0838.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair0838 783 838 80 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query0838 holo_map080 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 58 57 8 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0817 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    58 13 57 88 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0862 ordered_query0928 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 13 58 12 88 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3832
    ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 13 12 8 1 9 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0783_0892 :
    rowColumnCheck integerGrams directData pair0783 892 = true :=
  row_decoded_column integerGrams directData pair0783 pair0892 892 pair_query0892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0892 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0783 pair0892 12 57 14 59 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0783.permutations
    pair_query0892.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair0892 783 892 80 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query0892 holo_map080 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 59 57 136 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0818 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    59 14 57 216 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0863 ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14 59 12 216 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3833
    ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 14 12 136 1 9 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0783_0945 :
    rowColumnCheck integerGrams directData pair0783 945 = true :=
  row_decoded_column integerGrams directData pair0783 pair0945 945 pair_query0945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair0945 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0783 pair0945 12 57 15 60 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0783.permutations
    pair_query0945.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair0945 783 945 80 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query0945 holo_map080 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 60 57 128 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0819 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    60 15 57 208 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0864 ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15 60 12 208 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3834
    ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 15 12 128 1 9 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3879 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0783_1285 :
    rowColumnCheck integerGrams directData pair0783 1285 = true :=
  row_decoded_column integerGrams directData pair0783 pair1285 1285 pair_query1285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1285 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0783 pair1285 12 57 22 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0783.permutations
    pair_query1285.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair1285 783 1285 80 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query1285 holo_map080 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 64 57 2 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0826 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 64 22 57 82 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0868 ordered_query1531 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 22 64 12 82 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3841 ordered_query4300 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 64 22 12 2 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3883 ordered_query1486 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_0783_1573 :
    rowColumnCheck integerGrams directData pair0783 1573 = true :=
  row_decoded_column integerGrams directData pair0783 pair1573 1573 pair_query1573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1573 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0783 pair1573 12 57 29 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0783.permutations
    pair_query1573.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair1573 783 1573 80 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query1573 holo_map080 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29 65 57 34 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0833 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 65 29 57 114 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0869 ordered_query2000 First066Data.first066_mixed_map114
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 29 65 12 114 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3848 ordered_query4367 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 65 29 12 34 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3884 ordered_query1955
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_0783_1812 :
    rowColumnCheck integerGrams directData pair0783 1812 = true :=
  row_decoded_column integerGrams directData pair0783 pair1812 1812 pair_query1812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1812 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0783 pair1812 12 57 36 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0783.permutations
    pair_query1812.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair1812 783 1812 80 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query1812 holo_map080 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36 66 57 32 1 6 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0840 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 66 36 57 112 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0870 ordered_query2469 First066Data.first066_mixed_map112
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 36 66 12 112 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3855 ordered_query4434 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 36 12 32 1 9 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3885 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0376 (by decide +kernel) )) scalar063_03)

theorem coefficient_0783_1829 :
    rowColumnCheck integerGrams directData pair0783 1829 = true :=
  row_decoded_column integerGrams directData pair0783 pair1829 1829 pair_query1829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1829 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0783 pair1829 12 57 37 53 0 0 0 0 0 pair_query0783.permutations pair_query1829.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0783 pair1829 783 1829 80 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0783 pair_query1829 holo_map080 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    37 53 57 65 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 53 37 57 17 1 6 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 53 12 17 1 30 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3856 ordered_query3563
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 37 12 65 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3872 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0783_1938 :
    rowColumnCheck integerGrams directData pair0783 1938 = true :=
  row_decoded_column integerGrams directData pair0783 pair1938 1938 pair_query1938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1938 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0783 pair1938 12 57 41 52 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0783.permutations
    pair_query1938.permutations (row_hnum_of_cached_queries integerGrams directData pair0783 pair1938 783 1938 80 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0783
    pair_query1938 holo_map080 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 52 57 69 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0845 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    52 41 57 21 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0856 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 52 12 21 2 24 18 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3860
    ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 41 12 69 2 24 18 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3871 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690
    (by decide +kernel) )) scalar056_12)

theorem coefficient_0783_1962 :
    rowColumnCheck integerGrams directData pair0783 1962 = true :=
  row_decoded_column integerGrams directData pair0783 pair1962 1962 pair_query1962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1962 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0783
    pair1962 12 57 42 51 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0783.permutations pair_query1962.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0783 pair1962 783 1962 80 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0783 pair_query1962 holo_map080
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 42 51 57 5 2 9 21 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0846 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 42 57 85 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0855 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 51 12 85 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3861 ordered_query3429
    mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 42 12 5 2 24 18 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3870 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )) scalar056_00)

theorem coefficient_0783_1982 :
    rowColumnCheck integerGrams directData pair0783 1982 = true :=
  row_decoded_column integerGrams directData pair0783 pair1982 1982 pair_query1982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0783 pair1982 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0783 pair1982 12 57 43 47 0 0 0 0 0 pair_query0783.permutations pair_query1982.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0783 pair1982 783 1982 80 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0783 pair_query1982 holo_map080 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 47 57 1 1 6 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 47 43 57 81 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 47 12 81 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3862 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 43 12 1 1 30 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3866 ordered_query2893
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0784_0129 :
    rowColumnCheck integerGrams directData pair0784 129 = true :=
  row_decoded_column integerGrams directData pair0784 pair0129 129 pair_query0129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0129 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784
    pair0129 12 58 1 63 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0784.permutations pair_query0129.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0784 pair0129 784 129 88 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0784 pair_query0129 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 63 58 72 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0805 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 63 1 58 16 1 6 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0867 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 63 12 16 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3887
    ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 1 12 72 2 7 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3949 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0784_0382 :
    rowColumnCheck integerGrams directData pair0784 382 = true :=
  row_decoded_column integerGrams directData pair0784 pair0382 382 pair_query0382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784 pair0382 12 58 5 62 0 0 0 0 0 pair_query0784.permutations pair_query0382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0784 pair0382 784 382 88 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0784 pair_query0382 holo_map088 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5
    62 58 76 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 5 58 20 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 62 12 20 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3891 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 5 12 76 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3948 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0784_0619 :
    rowColumnCheck integerGrams directData pair0784 619 = true :=
  row_decoded_column integerGrams directData pair0784 pair0619 619 pair_query0619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0619 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784 pair0619 12 58 9 61 0 0 0 0 0 pair_query0784.permutations pair_query0619.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0784 pair0619 784 619 88 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0784 pair_query0619 holo_map088 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9
    61 58 12 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 61 9 58 84 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 61 12 84 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3895 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 9 12 12 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3947 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0784_0784 :
    rowColumnCheck integerGrams directData pair0784 784 = true :=
  row_decoded_column integerGrams directData pair0784 pair0784 784 pair_query0784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0784 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0784 pair0784 12 58 12 58 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0784.permutations
    pair_query0784.permutations (row_hnum_of_cached_queries integerGrams directData pair0784 pair0784 784 784 88 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0784
    pair_query0784 holo_map088 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 58 58 0 0 12 58 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0862 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 58 12 58 88 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0862 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 12 58 12 88 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3898 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    58 12 12 0 0 58 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3944 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3898 (by decide +kernel) )) scalar030_06)

theorem coefficient_0784_0837 :
    rowColumnCheck integerGrams directData pair0784 837 = true :=
  row_decoded_column integerGrams directData pair0784 pair0837 837 pair_query0837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0837 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784
    pair0837 12 58 13 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0784.permutations pair_query0837.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0784 pair0837 784 837 88 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0784 pair_query0837 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 57 58 8 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0817 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 13 58 80 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0861 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 57 12 80 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3899
    ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 13 12 8 1 19 13 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3943 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0784_0893 :
    rowColumnCheck integerGrams directData pair0784 893 = true :=
  row_decoded_column integerGrams directData pair0784 pair0893 893 pair_query0893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0893 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784 pair0893 12 58 14 60 0 0 0 0 0 pair_query0784.permutations pair_query0893.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0784 pair0893 784 893 88 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0784 pair_query0893 holo_map088 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 60
    58 136 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 14 58 208 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query0996 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 14 60 12 208 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3900 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 14 12 136 1 29 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0784_0944 :
    rowColumnCheck integerGrams directData pair0784 944 = true :=
  row_decoded_column integerGrams directData pair0784 pair0944 944 pair_query0944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair0944 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784 pair0944 12 58 15 59 0 0 0 0 0 pair_query0784.permutations pair_query0944.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0784 pair0944 784 944 88 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0784 pair_query0944 holo_map088 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 59
    58 128 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 15 58 216 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 59 12 216 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3901 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 15 12 128 1 39 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3945 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0784_1858 :
    rowColumnCheck integerGrams directData pair0784 1858 = true :=
  row_decoded_column integerGrams directData pair0784 pair1858 1858 pair_query1858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair1858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784 pair1858 12 58 38 53 0 0 0 0 0 pair_query0784.permutations pair_query1858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0784 pair1858 784 1858 88 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0784 pair_query1858 holo_map088 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    38 53 58 73 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query3609 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 53 38 58 17 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 53 12 17 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query3563
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 53 38 12 73 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3939 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0784_1983 :
    rowColumnCheck integerGrams directData pair0784 1983 = true :=
  row_decoded_column integerGrams directData pair0784 pair1983 1983 pair_query1983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0784 pair1983 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0784 pair1983 12 58 43 48 0 0 0 0 0 pair_query0784.permutations pair_query1983.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0784 pair1983 784 1983 88 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0784 pair_query1983 holo_map088 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 48 58 1 1 6 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 48 43 58 89 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 48 12 89 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3929 ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 43 12 1 1 31 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3934 ordered_query2893
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) )) scalar065_10)

theorem coefficient_0785_0194 :
    rowColumnCheck integerGrams directData pair0785 194 = true :=
  row_decoded_column integerGrams directData pair0785 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0194 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785
    pair0194 12 59 2 63 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0785.permutations pair_query0194.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0785 pair0194 785 194 216 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0785 pair_query0194 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 63 59 200 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0806 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 63 2 59 16 1 6 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0867 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 63 12 16 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3955
    ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 2 12 200 2 7 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4016 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0785_0443 :
    rowColumnCheck integerGrams directData pair0785 443 = true :=
  row_decoded_column integerGrams directData pair0785 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0443 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785 pair0443 12 59 6 62 0 0 0 0 0 pair_query0785.permutations pair_query0443.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0785 pair0443 785 443 216 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0785 pair_query0443 holo_map216 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6
    62 59 204 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 6 59 20 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 62 12 20 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3959 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 6 12 204 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4015 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0785_0676 :
    rowColumnCheck integerGrams directData pair0785 676 = true :=
  row_decoded_column integerGrams directData pair0785 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0676 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785 pair0676 12 59 10 61 0 0 0 0 0 pair_query0785.permutations pair_query0676.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0785 pair0676 785 676 216 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0785 pair_query0676 holo_map216 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    10 61 59 140 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 61 10 59 84 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 61 12 84 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3963 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 10 12 140 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4014 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0785_0785 :
    rowColumnCheck integerGrams directData pair0785 785 = true :=
  row_decoded_column integerGrams directData pair0785 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0785 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0785 pair0785 12 59 12 59 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0785.permutations
    pair_query0785.permutations (row_hnum_of_cached_queries integerGrams directData pair0785 pair0785 785 785 216 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0785
    pair_query0785 holo_map216 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 59 59 0 0 12 59 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0863 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 59 12 59 216 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0863 ordered_query0863 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 12 59 12 216 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3965 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    59 12 12 0 0 59 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4012 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3965 (by decide +kernel) )) scalar030_06)

theorem coefficient_0785_0840 :
    rowColumnCheck integerGrams directData pair0785 840 = true :=
  row_decoded_column integerGrams directData pair0785 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0840 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785 pair0840 12 59 13 60 0 0 0 0 0 pair_query0785.permutations pair_query0840.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0785 pair0840 785 840 216 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0785 pair_query0840 holo_map216 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 60 59 8 1 3 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 13 59 208 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query0930 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 13 60 12 208 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3966 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 13 12 8 1 29 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0785_0890 :
    rowColumnCheck integerGrams directData pair0785 890 = true :=
  row_decoded_column integerGrams directData pair0785 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0890 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785
    pair0890 12 59 14 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0785.permutations pair_query0890.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0785 pair0890 785 890 216 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0785 pair_query0890 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 57 59 136 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0818 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 14 59 80 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0861 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 57 12 80 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3967
    ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 14 12 136 1 19 13
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4010 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0785_0943 :
    rowColumnCheck integerGrams directData pair0785 943 = true :=
  row_decoded_column integerGrams directData pair0785 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair0943 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785 pair0943 12 59 15 58 0 0 0 0 0 pair_query0785.permutations pair_query0943.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0785 pair0943 785 943 216 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0785 pair_query0943 holo_map216 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    15 58 59 128 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 58 15 59 88 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query1064 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 15 58 12 88 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3968 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 15 12 128 1 29 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4011 ordered_query1017
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0785_1886 :
    rowColumnCheck integerGrams directData pair0785 1886 = true :=
  row_decoded_column integerGrams directData pair0785 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair1886 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785 pair1886 12 59 39 53 0 0 0 0 0 pair_query0785.permutations pair_query1886.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0785 pair1886 785 1886 216 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0785 pair_query1886 holo_map216 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    39 53 59 201 3 1 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query3610 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 53 39 59 17 1 6 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 53 12 17 1 32 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query3563
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 53 39 12 201 3 16 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4006 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0785_1984 :
    rowColumnCheck integerGrams directData pair0785 1984 = true :=
  row_decoded_column integerGrams directData pair0785 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0785 pair1984 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0785 pair1984 12 59 43 49 0 0 0 0 0 pair_query0785.permutations pair_query1984.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0785 pair1984 785 1984 216 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0785 pair_query1984 holo_map216 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 49 59 1 1 6 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0847 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 49 43 59 217 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 49 12 217 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3996 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 43 12 1 1 32 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4002 ordered_query2893
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) )) scalar065_10)

theorem coefficient_0786_0258 :
    rowColumnCheck integerGrams directData pair0786 258 = true :=
  row_decoded_column integerGrams directData pair0786 pair0258 258 pair_query0258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0786 pair0258 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0786
    pair0258 12 60 3 63 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0786.permutations pair_query0258.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0786 pair0258 786 258 208 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0786 pair_query0258 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 63 60 192 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0807 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 63 3 60 16 1 6 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0867 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 63 12 16 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4023
    ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 3 12 192 2 7 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4083 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0786_0503 :
    rowColumnCheck integerGrams directData pair0786 503 = true :=
  row_decoded_column integerGrams directData pair0786 pair0503 503 pair_query0503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0786 pair0503 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0786 pair0503 12 60 7 62 0 0 0 0 0 pair_query0786.permutations pair_query0503.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0786 pair0503 786 503 208 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0786 pair_query0503 holo_map208 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7
    62 60 196 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 7 60 20 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 62 12 20 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4027 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 7 12 196 2 7 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4082 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0786_0732 :
    rowColumnCheck integerGrams directData pair0786 732 = true :=
  row_decoded_column integerGrams directData pair0786 pair0732 732 pair_query0732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0786 pair0732 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0786 pair0732 12 60 11 61 0 0 0 0 0 pair_query0786.permutations pair_query0732.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0786 pair0732 786 732 208 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0786 pair_query0732 holo_map208 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    11 61 60 132 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 61 11 60 84 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 61 12 84 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4031 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 11 12 132 2 7 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4081 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_0786_0786 :
    rowColumnCheck integerGrams directData pair0786 786 = true :=
  row_decoded_column integerGrams directData pair0786 pair0786 786 pair_query0786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0786 pair0786 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0786 pair0786 12 60 12 60 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0786.permutations
    pair_query0786.permutations (row_hnum_of_cached_queries integerGrams directData pair0786 pair0786 786 786 208 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0786
    pair_query0786 holo_map208 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 60 60 0 0 12 60 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0864 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 60 12 60 208 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0864 ordered_query0864 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 12 60 12 208 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4032 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    60 12 12 0 0 60 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4080 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4032 (by decide +kernel) )) scalar030_06)

theorem coefficient_0786_0839 :
    rowColumnCheck integerGrams directData pair0786 839 = true :=
  row_decoded_column integerGrams directData pair0786 pair0839 839 pair_query0839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0786 pair0839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0786 pair0839 12 60 13 59 0 0 0 0 0 pair_query0786.permutations pair_query0839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0786 pair0839 786 839 208 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0786 pair_query0839 holo_map208 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    13 59 60 8 1 3 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 13 60 216 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query0931 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 59 12 216 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4033 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 13 12 8 1 39 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0883 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0786_0891 :
    rowColumnCheck integerGrams directData pair0786 891 = true :=
  row_decoded_column integerGrams directData pair0786 pair0891 891 pair_query0891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0786 pair0891 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0786 pair0891 12 60 14 58 0 0 0 0 0 pair_query0786.permutations pair_query0891.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0786 pair0891 786 891 208 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0786 pair_query0891 holo_map208 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    14 58 60 136 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0818 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 58 14 60 88 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query0998 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 14 58 12 88 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4034 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 58 14 12 136 1 39 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4078 ordered_query0950
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
